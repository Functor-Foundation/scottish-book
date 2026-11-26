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
import Funktor.Open.P166.Circle

/-!
# Scottish Book Problem 166: homeomorphisms of the circle supported in a ball

* `bump q₀ r`: the function `q ↦ max (r - dist q q₀) 0` on the circle `ℝ / ℤ`.
* `bumpMap q₀ r ε`: the map `q ↦ q + ε * bump q₀ r q`; for `0 ≤ ε < 1` it is a homeomorphism
  (`bumpHomeo`) equal to the identity outside the ball `B(q₀, r)` and mapping the ball to itself.
* `not_countable_levelGroup`: if a continuous function `f` on the circle is constant on a
  nonempty open set, then the group of homeomorphisms preserving `f` is uncountable.
* `line_circle`: the statement `scottish_book_166.variants.line_circle`.
-/

namespace Funktor.Open.P166

open ScottishBook166 Set Filter Topology

/-- The function `q ↦ max (r - dist q q₀) 0` on the circle. -/
noncomputable def bump (q₀ : UnitAddCircle) (r : ℝ) (q : UnitAddCircle) : ℝ :=
  max (r - dist q q₀) 0

theorem bump_nonneg (q₀ : UnitAddCircle) (r : ℝ) (q : UnitAddCircle) : 0 ≤ bump q₀ r q :=
  le_max_right _ _

theorem bump_le (q₀ : UnitAddCircle) {r : ℝ} (hr : 0 ≤ r) (q : UnitAddCircle) :
    bump q₀ r q ≤ r :=
  max_le (by linarith [dist_nonneg (x := q) (y := q₀)]) hr

theorem bump_self (q₀ : UnitAddCircle) {r : ℝ} (hr : 0 ≤ r) : bump q₀ r q₀ = r := by
  rw [bump, dist_self, sub_zero, max_eq_left hr]

theorem bump_eq_zero (q₀ : UnitAddCircle) (r : ℝ) {q : UnitAddCircle}
    (h : q ∉ Metric.ball q₀ r) : bump q₀ r q = 0 := by
  rw [Metric.mem_ball, not_lt] at h
  exact max_eq_right (by linarith)

theorem continuous_bump (q₀ : UnitAddCircle) (r : ℝ) : Continuous (bump q₀ r) :=
  (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const

theorem bump_lipschitz (q₀ : UnitAddCircle) (r : ℝ) (q q' : UnitAddCircle) :
    |bump q₀ r q - bump q₀ r q'| ≤ dist q q' := by
  have h1 := abs_max_sub_max_le_abs (r - dist q q₀) (r - dist q' q₀) 0
  have h2 := abs_dist_sub_le q' q q₀
  have h3 : (r - dist q q₀) - (r - dist q' q₀) = dist q' q₀ - dist q q₀ := by ring
  rw [h3] at h1
  rw [dist_comm q' q] at h2
  exact h1.trans h2

/-- The map `q ↦ q + ε * bump q₀ r q` of the circle. -/
noncomputable def bumpMap (q₀ : UnitAddCircle) (r ε : ℝ) (q : UnitAddCircle) : UnitAddCircle :=
  q + ((ε * bump q₀ r q : ℝ) : UnitAddCircle)

theorem continuous_bumpMap (q₀ : UnitAddCircle) (r ε : ℝ) : Continuous (bumpMap q₀ r ε) :=
  continuous_id.add
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul (continuous_bump q₀ r)))

theorem bumpMap_of_notMem (q₀ : UnitAddCircle) (r ε : ℝ) {q : UnitAddCircle}
    (h : q ∉ Metric.ball q₀ r) : bumpMap q₀ r ε q = q := by
  rw [bumpMap, bump_eq_zero q₀ r h, mul_zero, AddCircle.coe_zero, add_zero]

theorem bumpMap_injective (q₀ : UnitAddCircle) (r : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1) :
    Function.Injective (bumpMap q₀ r ε) := by
  intro q q' h
  have h1 : q - q' = ((ε * bump q₀ r q' - ε * bump q₀ r q : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  have h2 : dist q q' ≤ ε * dist q q' := by
    calc dist q q' = ‖q - q'‖ := dist_eq_norm _ _
      _ = ‖((ε * bump q₀ r q' - ε * bump q₀ r q : ℝ) : UnitAddCircle)‖ := by rw [h1]
      _ ≤ ‖(ε * bump q₀ r q' - ε * bump q₀ r q : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
      _ = ε * |bump q₀ r q' - bump q₀ r q| := by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hε.1]
      _ ≤ ε * dist q q' := by
        have := bump_lipschitz q₀ r q' q
        rw [dist_comm] at this
        exact mul_le_mul_of_nonneg_left this hε.1
  have h3 : dist q q' ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := mul_pos (sub_pos.2 hε.2) hpos
    linarith
  exact dist_le_zero.1 h3

theorem bumpMap_surjective (q₀ : UnitAddCircle) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    Function.Surjective (bumpMap q₀ r ε) := by
  let F : ℝ → ℝ := fun x ↦ x + ε * bump q₀ r (x : UnitAddCircle)
  have hF : Continuous F := continuous_id.add
    (continuous_const.mul ((continuous_bump q₀ r).comp (AddCircle.continuous_mk' 1)))
  have hlow : ∀ x, x ≤ F x := fun x ↦
    le_add_of_nonneg_right (mul_nonneg hε (bump_nonneg _ _ _))
  have hup : ∀ x, F x ≤ x + ε * r := fun x ↦ by
    have := mul_le_mul_of_nonneg_left (bump_le q₀ hr (x : UnitAddCircle)) hε
    show x + ε * bump q₀ r (x : UnitAddCircle) ≤ x + ε * r
    linarith
  have hsurj : Function.Surjective F :=
    hF.surjective (tendsto_atTop_mono hlow tendsto_id)
      (tendsto_atBot_mono hup (tendsto_atBot_add_const_right _ _ tendsto_id))
  intro q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(x : UnitAddCircle), ?_⟩
  show (x : UnitAddCircle) + ((ε * bump q₀ r (x : UnitAddCircle) : ℝ) : UnitAddCircle)
    = (y : UnitAddCircle)
  rw [← AddCircle.coe_add]
  exact congrArg _ hx

theorem bumpMap_mem_ball (q₀ : UnitAddCircle) (r : ℝ) {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) 1)
    {q : UnitAddCircle} (hq : q ∈ Metric.ball q₀ r) : bumpMap q₀ r ε q ∈ Metric.ball q₀ r := by
  by_contra h
  have h1 := bumpMap_injective q₀ r hε (bumpMap_of_notMem q₀ r ε h)
  rw [h1] at h
  exact h hq

/-- For `0 ≤ ε < 1` the map `bumpMap q₀ r ε` is a homeomorphism of the circle. -/
noncomputable def bumpHomeo (q₀ : UnitAddCircle) {r ε : ℝ} (hr : 0 ≤ r)
    (hε : ε ∈ Ico (0 : ℝ) 1) : UnitAddCircle ≃ₜ UnitAddCircle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (bumpMap q₀ r ε)
      ⟨bumpMap_injective q₀ r hε, bumpMap_surjective q₀ hr hε.1⟩)
    (continuous_bumpMap q₀ r ε)

theorem bumpHomeo_apply (q₀ : UnitAddCircle) {r ε : ℝ} (hr : 0 ≤ r) (hε : ε ∈ Ico (0 : ℝ) 1)
    (q : UnitAddCircle) : bumpHomeo q₀ hr hε q = bumpMap q₀ r ε q := rfl

/-- If a continuous function `f` on the circle is constant on a nonempty open set, then the group
of homeomorphisms preserving `f` is uncountable. -/
theorem not_countable_levelGroup (f : C(UnitAddCircle, ℝ)) {U : Set UnitAddCircle}
    (hU : IsOpen U) {q₀ : UnitAddCircle} (hq₀ : q₀ ∈ U) (hconst : ∀ q ∈ U, f q = f q₀) :
    ¬ Countable (levelGroup ⇑f) := by
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 hU q₀ hq₀
  obtain ⟨r, hr, hr1, hball⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Metric.ball q₀ r ⊆ U :=
    ⟨min r' 1, lt_min hr' one_pos, min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball'⟩
  intro hcount
  have hmem : ∀ ε : Ico (0 : ℝ) 1, bumpHomeo q₀ hr.le ε.2 ∈ levelGroup ⇑f := by
    intro ε q
    rw [bumpHomeo_apply]
    by_cases hq : q ∈ Metric.ball q₀ r
    · rw [hconst _ (hball (bumpMap_mem_ball q₀ r ε.2 hq)), hconst _ (hball hq)]
    · rw [bumpMap_of_notMem q₀ r ε.1 hq]
  let Ψ : Ico (0 : ℝ) 1 → levelGroup ⇑f := fun ε ↦ ⟨bumpHomeo q₀ hr.le ε.2, hmem ε⟩
  have hΨ : Function.Injective Ψ := by
    intro ε ε' h
    have h1 : bumpHomeo q₀ hr.le ε.2 q₀ = bumpHomeo q₀ hr.le ε'.2 q₀ :=
      congrArg (fun T : levelGroup ⇑f ↦ (T : UnitAddCircle ≃ₜ UnitAddCircle) q₀) h
    rw [bumpHomeo_apply, bumpHomeo_apply, bumpMap, bumpMap, bump_self q₀ hr.le,
      add_right_inj] at h1
    have hI : ∀ δ : Ico (0 : ℝ) 1, (δ : ℝ) * r ∈ Ico (0 : ℝ) (0 + 1) := fun δ ↦ by
      refine ⟨mul_nonneg δ.2.1 hr.le, ?_⟩
      have := δ.2.2
      have h0 := δ.2.1
      nlinarith
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hI ε) (hI ε')).1 h1
    exact Subtype.ext (mul_right_cancel₀ hr.ne' h2)
  have hc : Countable (Ico (0 : ℝ) 1) := hΨ.countable
  have h2 : Cardinal.mk (Ico (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ico_real zero_lt_one] at h2
  exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)

/-- Scottish Book Problem 166 for `M` = line, `N` = circle:
`scottish_book_166.variants.line_circle`. The function `f₀` is the distance to the nearest
integer. The group `G^ℝ_{f₀}` is countable and contains an element of infinite order. A group
`G^{S¹}_f` is uncountable if `f` is constant on some nonempty open set, and consists of elements
of finite order otherwise. -/
theorem line_circle : type_of% @scottish_book_166.variants.line_circle := by
  refine ⟨f₀, fun f ↦ ⟨fun e ↦ ?_⟩⟩
  have hc : Countable (levelGroup ⇑f) := by
    have := countable_levelGroup_f₀
    exact e.symm.injective.countable
  have hno : ∀ U : Set UnitAddCircle, IsOpen U → U.Nonempty →
      ∃ q ∈ U, ∃ q' ∈ U, f q ≠ f q' := by
    rintro U hU ⟨q₀, hq₀⟩
    by_contra hcon
    push Not at hcon
    exact not_countable_levelGroup f hU hq₀ (fun q hq ↦ hcon q hq q₀ hq₀) hc
  obtain ⟨k, hk, hpow⟩ := exists_pow_eq_one hno (e shift : levelGroup ⇑f) (e shift).2
  have h1 : (e shift) ^ k = 1 := Subtype.ext (by simpa using hpow)
  have h2 : e (shift ^ k) = 1 := by rw [map_pow, h1]
  have h3 : shift ^ k = 1 := e.injective (by rw [h2, map_one])
  exact shift_pow_ne_one hk h3

end Funktor.Open.P166

#print axioms Funktor.Open.P166.line_circle
