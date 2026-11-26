/-
Copyright 2026 Functor Foundation.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Funktor.Open.P166.Main

/-!
# Scottish Book Problem 166: homeomorphisms of the line preserving a function

Tools for the case `M` = line, `N` = circle of Ulam's question.

* `const_on_uIcc_of_fixed`: if an increasing homeomorphism `S` of the line preserves a continuous
  function `g` and has a fixed point, then `g` is constant on the interval between `x` and `S x`,
  for every `x` (the orbit of `x`, forwards or backwards, converges, and `g` is constant along
  orbits).
* `NoLevelInterval`, `eq_self_of_fixed`: hence, if `g` is not constant on any nondegenerate
  interval, `S` is the identity.
* `countable_levelGroup`: if all level sets of `g` are countable, the group `G^ℝ_g` is countable
  (an element is determined by its values at `0` and `1`).
* `f₀`: the distance to the nearest integer; `countable_levelGroup_f₀`; `shift` (translation by
  one) is an element of `G^ℝ_{f₀}` of infinite order (`shift_pow_ne_one`).
-/

namespace Funktor.Open.P166

open ScottishBook166 Set Filter Topology

/-- The orbit of a point moved towards a fixed point by a monotone map converges. -/
theorem exists_tendsto_iterate {R : ℝ → ℝ} (hR : Monotone R) {p x : ℝ} (hp : R p = p)
    (h : (x ≤ R x ∧ x ≤ p) ∨ (R x ≤ x ∧ p ≤ x)) :
    ∃ y, Tendsto (fun n ↦ R^[n] x) atTop (𝓝 y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨_, tendsto_atTop_ciSup (hR.monotone_iterate_of_le_map h1) ⟨p, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have := hR.iterate n h2
    rw [Function.iterate_fixed hp] at this
    exact this
  · refine ⟨_, tendsto_atTop_ciInf (hR.antitone_iterate_of_map_le h1) ⟨p, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have := hR.iterate n h2
    rw [Function.iterate_fixed hp] at this
    exact this

/-- If the orbit of `x` under a monotone map `R` preserving a continuous function `g` converges to
`y`, then `g = g y` on the interval between `x` and `R x`. -/
theorem eq_of_tendsto_iterate {R : ℝ → ℝ} (hR : Monotone R) {g : ℝ → ℝ} (hg : Continuous g)
    (hgR : ∀ x, g (R x) = g x) {x y : ℝ} (hy : Tendsto (fun n ↦ R^[n] x) atTop (𝓝 y))
    {z : ℝ} (hz : z ∈ uIcc x (R x)) : g z = g y := by
  have hinv : ∀ n w, g (R^[n] w) = g w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [Function.iterate_succ_apply, ih, hgR]
  have hy' : Tendsto (fun n ↦ R^[n] (R x)) atTop (𝓝 y) := by
    have := (tendsto_add_atTop_iff_nat 1).2 hy
    simpa only [Function.iterate_succ_apply] using this
  have hmem : ∀ n, R^[n] z ∈ uIcc (R^[n] x) (R^[n] (R x)) := fun n ↦
    (hR.iterate n).image_uIcc_subset (mem_image_of_mem _ hz)
  have hz' : Tendsto (fun n ↦ R^[n] z) atTop (𝓝 y) := by
    have hmin := hy.min hy'
    have hmax := hy.max hy'
    rw [min_self] at hmin
    rw [max_self] at hmax
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax (fun n ↦ (hmem n).1)
      (fun n ↦ (hmem n).2)
  have h1 : Tendsto (fun n ↦ g (R^[n] z)) atTop (𝓝 (g y)) := (hg.tendsto y).comp hz'
  have h2 : Tendsto (fun n ↦ g (R^[n] z)) atTop (𝓝 (g z)) := by
    simp only [hinv]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 h1

/-- If an increasing homeomorphism `S` of the line preserves a continuous function `g` and has a
fixed point, then `g` is constant on the interval between `x` and `S x`. -/
theorem const_on_uIcc_of_fixed (S : ℝ ≃ₜ ℝ) (hS : StrictMono S) {g : ℝ → ℝ} (hg : Continuous g)
    (hgS : ∀ x, g (S x) = g x) {p : ℝ} (hp : S p = p) (x : ℝ) :
    ∀ z ∈ uIcc x (S x), g z = g x := by
  have hS' : StrictMono S.symm := fun a b hab ↦ hS.lt_iff_lt.1 (by simpa using hab)
  have hgS' : ∀ x, g (S.symm x) = g x := fun x ↦ by
    rw [← hgS (S.symm x), S.apply_symm_apply]
  have hp' : S.symm p = p := by
    rw [S.symm_apply_eq, hp]
  have key : ∃ y, ∀ z ∈ uIcc x (S x), g z = g y := by
    rcases le_total x (S x) with h1 | h1 <;> rcases le_total x p with h2 | h2
    · obtain ⟨y, hy⟩ := exists_tendsto_iterate hS.monotone hp (Or.inl ⟨h1, h2⟩)
      exact ⟨y, fun z hz ↦ eq_of_tendsto_iterate hS.monotone hg hgS hy hz⟩
    · obtain ⟨y, hy⟩ := exists_tendsto_iterate (x := S x) hS'.monotone hp'
        (Or.inr ⟨by simpa using h1, h2.trans h1⟩)
      refine ⟨y, fun z hz ↦ eq_of_tendsto_iterate hS'.monotone hg hgS' hy ?_⟩
      rw [S.symm_apply_apply, uIcc_comm]
      exact hz
    · obtain ⟨y, hy⟩ := exists_tendsto_iterate (x := S x) hS'.monotone hp'
        (Or.inl ⟨by simpa using h1, h1.trans h2⟩)
      refine ⟨y, fun z hz ↦ eq_of_tendsto_iterate hS'.monotone hg hgS' hy ?_⟩
      rw [S.symm_apply_apply, uIcc_comm]
      exact hz
    · obtain ⟨y, hy⟩ := exists_tendsto_iterate hS.monotone hp (Or.inr ⟨h1, h2⟩)
      exact ⟨y, fun z hz ↦ eq_of_tendsto_iterate hS.monotone hg hgS hy hz⟩
  obtain ⟨y, hy⟩ := key
  intro z hz
  rw [hy z hz, hy x left_mem_uIcc]

/-- `g` is not constant on any nondegenerate interval. -/
def NoLevelInterval (g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ z ∈ Icc a b, g z ≠ g a

/-- An increasing homeomorphism of the line with a fixed point, preserving a continuous function
that is not constant on any interval, is the identity. -/
theorem eq_self_of_fixed (S : ℝ ≃ₜ ℝ) (hS : StrictMono S) {g : ℝ → ℝ} (hg : Continuous g)
    (hgS : ∀ x, g (S x) = g x) (hno : NoLevelInterval g) {p : ℝ} (hp : S p = p) (x : ℝ) :
    S x = x := by
  by_contra hx
  have key := const_on_uIcc_of_fixed S hS hg hgS hp x
  rcases lt_or_gt_of_ne hx with h | h
  · obtain ⟨z, hz, hne⟩ := hno (S x) x h
    apply hne
    rw [key z (by rw [uIcc_of_ge h.le]; exact hz), key (S x) right_mem_uIcc]
  · obtain ⟨z, hz, hne⟩ := hno x (S x) h
    exact hne (key z (by rw [uIcc_of_le h.le]; exact hz))

/-- A function with countable level sets is not constant on any nondegenerate interval. -/
theorem noLevelInterval_of_countable {g : ℝ → ℝ} (h : ∀ c, {x | g x = c}.Countable) :
    NoLevelInterval g := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  have hsub : Icc a b ⊆ {x | g x = g a} := fun z hz ↦ hcon z hz
  have h2 : Cardinal.mk (Icc a b) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.2 ((h (g a)).mono hsub)
  rw [Cardinal.mk_Icc_real hab] at h2
  exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)

/-- If all level sets of a continuous function `g` on the line are countable, then the group of
homeomorphisms preserving `g` is countable: an element is determined by its values at `0` and
`1`. -/
theorem countable_levelGroup {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ c, {x | g x = c}.Countable) : Countable (levelGroup g) := by
  have hno := noLevelInterval_of_countable h
  have := (h (g 0)).to_subtype
  have := (h (g 1)).to_subtype
  let Φ : levelGroup g → {x | g x = g 0} × {x | g x = g 1} := fun T ↦
    (⟨(T : ℝ ≃ₜ ℝ) 0, T.2 0⟩, ⟨(T : ℝ ≃ₜ ℝ) 1, T.2 1⟩)
  refine Function.Injective.countable (f := Φ) ?_
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hAB
  have h0 : A 0 = B 0 := congrArg (fun q ↦ (q.1 : ℝ)) hAB
  have h1 : A 1 = B 1 := congrArg (fun q ↦ (q.2 : ℝ)) hAB
  have hgA : ∀ y, g (A.symm y) = g y := fun y ↦ by
    have := hA (A.symm y)
    rw [A.apply_symm_apply] at this
    exact this.symm
  let S : ℝ ≃ₜ ℝ := B.trans A.symm
  have hS0 : S 0 = 0 := by
    show A.symm (B 0) = 0
    rw [← h0, A.symm_apply_apply]
  have hS1 : S 1 = 1 := by
    show A.symm (B 1) = 1
    rw [← h1, A.symm_apply_apply]
  have hSg : ∀ x, g (S x) = g x := fun x ↦ by
    show g (A.symm (B x)) = g x
    rw [hgA, hB x]
  have hmono : StrictMono S := by
    rcases S.continuous.strictMono_of_inj S.injective with hm | hm
    · exact hm
    · have := hm (zero_lt_one : (0 : ℝ) < 1)
      rw [hS0, hS1] at this
      exact absurd this (by norm_num)
  have hid : ∀ x, S x = x := eq_self_of_fixed S hmono hg hSg hno hS0
  apply Subtype.ext
  ext x
  have := hid x
  change A.symm (B x) = x at this
  rw [A.symm_apply_eq] at this
  exact this.symm

/-- The distance from `x` to the nearest integer, as the norm of the class of `x` in `ℝ / ℤ`. -/
noncomputable def f₀ : C(ℝ, ℝ) :=
  ⟨fun x ↦ ‖(x : UnitAddCircle)‖, continuous_norm.comp (AddCircle.continuous_mk' (1 : ℝ))⟩

theorem f₀_apply (x : ℝ) : f₀ x = ‖(x : UnitAddCircle)‖ := rfl

theorem countable_level_f₀ (c : ℝ) : {x | f₀ x = c}.Countable := by
  have hsub : {x | f₀ x = c} ⊆
      range (fun n : ℤ ↦ (n : ℝ) + c) ∪ range (fun n : ℤ ↦ (n : ℝ) - c) := by
    intro x hx
    have hx' : |x - round x| = c := by
      rw [← UnitAddCircle.norm_eq]
      exact hx
    rcases eq_or_eq_neg_of_abs_eq hx' with h | h
    · left
      refine ⟨round x, ?_⟩
      show ((round x : ℤ) : ℝ) + c = x
      linarith
    · right
      refine ⟨round x, ?_⟩
      show ((round x : ℤ) : ℝ) - c = x
      linarith
  exact ((countable_range _).union (countable_range _)).mono hsub

/-- The group `G^ℝ_{f₀}` is countable. -/
theorem countable_levelGroup_f₀ : Countable (levelGroup ⇑f₀) :=
  countable_levelGroup f₀.continuous countable_level_f₀

/-- The translation by one, as an element of `G^ℝ_{f₀}`. -/
noncomputable def shift : levelGroup ⇑f₀ :=
  ⟨Homeomorph.addRight (1 : ℝ), fun x ↦ by
    show ‖((x + 1 : ℝ) : UnitAddCircle)‖ = ‖(x : UnitAddCircle)‖
    rw [AddCircle.coe_add_period]⟩

/-- The translation by one has infinite order in `G^ℝ_{f₀}`. -/
theorem shift_pow_ne_one {k : ℕ} (hk : 0 < k) : shift ^ k ≠ 1 := by
  intro h
  have h1 : ((shift : ℝ ≃ₜ ℝ)) ^ k = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  have h2 : ∀ (n : ℕ) (x : ℝ), (⇑(shift : ℝ ≃ₜ ℝ))^[n] x = x + n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      show x + n + 1 = x + ((n + 1 : ℕ) : ℝ)
      push_cast
      ring
  have h3 : (⇑((shift : ℝ ≃ₜ ℝ) ^ k)) 0 = (k : ℝ) := by
    rw [coe_pow, h2, zero_add]
  rw [h1, Homeomorph.one_apply] at h3
  have : (k : ℝ) = 0 := h3.symm
  have : k = 0 := by exact_mod_cast this
  omega

end Funktor.Open.P166
