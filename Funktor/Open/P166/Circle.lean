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
import Funktor.Open.P166.Line

/-!
# Scottish Book Problem 166: homeomorphisms of the circle preserving a function without level arcs

* `exists_pow_eq_add_int`: let `g` be a continuous `1`-periodic function on the line that is not
  constant on any interval, and `H` an increasing homeomorphism of the line preserving `g`. Then
  some power `H ^ k`, `k ≥ 1`, is a translation by an integer. (Take a point `x₀` below the maximum
  of `g` and the last point `a` before `x₀` at which the maximum is attained. Reduced modulo one,
  the images of `x₀` under the powers of `H` accumulate somewhere, and near an accumulation point
  `g` is below its maximum, so two of the reduced images of `a` coincide. Then a power of `H`
  composed with an integer translation has a fixed point, and `eq_self_of_fixed` applies.)
* `exists_lift`: every homeomorphism of the circle `ℝ / ℤ` lifts to a homeomorphism of the line.
* `exists_pow_eq_one`: if a continuous function `f` on the circle is not constant on any nonempty
  open set, then every homeomorphism of the circle preserving `f` has finite order.
-/

namespace Funktor.Open.P166

open ScottishBook166 Set Filter Topology

/-- An increasing homeomorphism of the line preserving a continuous `1`-periodic function that is
not constant on any interval has a power that is a translation by an integer. -/
theorem exists_pow_eq_add_int {g : ℝ → ℝ} (hg : Continuous g) (hper : ∀ x, g (x + 1) = g x)
    (hno : NoLevelInterval g) (H : ℝ ≃ₜ ℝ) (hH : StrictMono H) (hgH : ∀ x, g (H x) = g x) :
    ∃ k : ℕ, 0 < k ∧ ∃ p : ℤ, ∀ x, (H ^ k) x = x + p := by
  -- periodicity under integer translations
  have hperZ : ∀ (n : ℤ) (x : ℝ), g (x + n) = g x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      have h2 : x + (((i : ℤ) + 1 : ℤ) : ℝ) = x + ((i : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [h2, hper, ih]
    | pred i ih =>
      intro x
      have h1 := hper (x + ((-(i : ℤ) - 1 : ℤ) : ℝ))
      have h2 : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(i : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h2, ih] at h1
      exact h1.symm
  have hfr : ∀ x, g (Int.fract x) = g x := fun x ↦ by
    have e : Int.fract x = x + ((-⌊x⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]; push_cast; ring
    rw [e, hperZ]
  -- the maximum of `g`
  obtain ⟨xm, -, hxm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)) hg.continuousOn
  have hmax : ∀ x, g x ≤ g xm := fun x ↦ by
    rw [← hfr x]
    exact isMaxOn_iff.1 hxm _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  -- a point below the maximum
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, g x₀ < g xm := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, -, hz⟩ := hno 0 1 zero_lt_one
    exact hz ((le_antisymm (hmax z) (hcon z)).trans (le_antisymm (hmax 0) (hcon 0)).symm)
  -- the last maximum point before `x₀`
  have hKne : ({x | g x = g xm} ∩ Iic x₀).Nonempty := by
    refine ⟨xm + ((-⌈xm - x₀⌉ : ℤ) : ℝ), hperZ _ _, ?_⟩
    have := Int.le_ceil (xm - x₀)
    show xm + ((-⌈xm - x₀⌉ : ℤ) : ℝ) ≤ x₀
    push_cast
    linarith
  have hKbdd : BddAbove ({x | g x = g xm} ∩ Iic x₀) := ⟨x₀, fun w hw ↦ hw.2⟩
  have hKcl : IsClosed ({x | g x = g xm} ∩ Iic x₀) :=
    (isClosed_eq hg continuous_const).inter isClosed_Iic
  obtain ⟨a, haK, hax₀, hale⟩ : ∃ a, g a = g xm ∧ a ≤ x₀ ∧
      ∀ w, g w = g xm → w ≤ x₀ → w ≤ a := by
    have hmem := hKcl.csSup_mem hKne hKbdd
    exact ⟨_, hmem.1, hmem.2, fun w h1 h2 ↦ le_csSup hKbdd ⟨h1, h2⟩⟩
  have hax : a < x₀ := lt_of_le_of_ne hax₀ (fun h ↦ by
    rw [h] at haK
    exact absurd haK hx₀.ne)
  have hgap : ∀ w, a < w → w ≤ x₀ → g w < g xm := fun w h1 h2 ↦
    lt_of_le_of_ne (hmax w) (fun h ↦ absurd (hale w h h2) (not_le.2 h1))
  -- powers of `H`
  have hmonoN : ∀ n : ℕ, StrictMono (H ^ n) := fun n ↦ by
    rw [coe_pow]
    exact hH.iterate n
  have hgHn : ∀ (n : ℕ) (x : ℝ), g ((H ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Homeomorph.mul_apply, hgH, ih]
  have hgapN : ∀ (n : ℕ) (w : ℝ), (H ^ n) a < w → w ≤ (H ^ n) x₀ → g w < g xm := by
    intro n w h1 h2
    obtain ⟨w', rfl⟩ := (H ^ n).surjective w
    rw [hgHn]
    exact hgap w' ((hmonoN n).lt_iff_lt.1 h1) ((hmonoN n).le_iff_le.1 h2)
  -- the orbits of `x₀` and `a`, reduced modulo one
  let y : ℕ → ℝ := fun n ↦ Int.fract ((H ^ n) x₀)
  let α : ℕ → ℝ := fun n ↦ (H ^ n) a - ⌊(H ^ n) x₀⌋
  have hy_def : ∀ n, y n = (H ^ n) x₀ - ⌊(H ^ n) x₀⌋ := fun n ↦ (Int.self_sub_floor _).symm
  have hα_def : ∀ n, α n = (H ^ n) a - ⌊(H ^ n) x₀⌋ := fun n ↦ rfl
  have hy_mem : ∀ n, y n ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hy_val : ∀ n, g (y n) = g x₀ := fun n ↦ by
    show g (Int.fract ((H ^ n) x₀)) = g x₀
    rw [hfr, hgHn]
  have hα_val : ∀ n, g (α n) = g xm := fun n ↦ by
    have e : α n = (H ^ n) a + ((-⌊(H ^ n) x₀⌋ : ℤ) : ℝ) := by
      rw [hα_def]; push_cast; ring
    rw [e, hperZ, hgHn, haK]
  have hα_lt : ∀ n, α n < y n := fun n ↦ by
    have := hmonoN n hax
    rw [hα_def, hy_def]
    linarith
  have hα_gap : ∀ n w, α n < w → w ≤ y n → g w < g xm := by
    intro n w h1 h2
    rw [hα_def] at h1
    rw [hy_def] at h2
    rw [← hperZ ⌊(H ^ n) x₀⌋ w]
    exact hgapN n _ (by linarith) (by linarith)
  -- an accumulation point of the reduced orbit of `x₀`
  obtain ⟨ys, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hy_mem
  have hys : g ys = g x₀ := by
    have h1 : Tendsto (fun n ↦ g (y (φ n))) atTop (𝓝 (g ys)) := (hg.tendsto ys).comp hlim
    have h2 : Tendsto (fun n ↦ g (y (φ n))) atTop (𝓝 (g x₀)) := by
      simp only [hy_val]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hopen : IsOpen {w | g w < g xm} := isOpen_lt hg continuous_const
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen ys (by
    show g ys < g xm
    rw [hys]
    exact hx₀)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds ys hη))
  have key : ∀ i j, y i ∈ Metric.ball ys η → y j ∈ Metric.ball ys η → α i ≤ α j := by
    intro i j hi hj
    by_contra hcon
    push Not at hcon
    have hi' := hi
    have hj' := hj
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hi' hj'
    have h1 : α i ≤ y j := by
      by_contra h
      push Not at h
      have hmem : α i ∈ Metric.ball ys η := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := hα_lt i
        constructor <;> linarith
      have hlt : g (α i) < g xm := hball hmem
      rw [hα_val] at hlt
      exact lt_irrefl _ hlt
    have hlt := hα_gap j (α i) hcon h1
    rw [hα_val] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, j, hij, hαeq⟩ : ∃ i j, i < j ∧ α i = α j := by
    have hi : y (φ N) ∈ Metric.ball ys η := hN N le_rfl
    have hj : y (φ (N + 1)) ∈ Metric.ball ys η := hN (N + 1) (Nat.le_succ N)
    exact ⟨φ N, φ (N + 1), hφ (Nat.lt_succ_self N),
      le_antisymm (key _ _ hi hj) (key _ _ hj hi)⟩
  -- a power of `H` composed with an integer translation has a fixed point
  obtain ⟨k, hk⟩ : ∃ k, j = k + i := ⟨j - i, by omega⟩
  have hkpos : 0 < k := by omega
  refine ⟨k, hkpos, ⌊(H ^ j) x₀⌋ - ⌊(H ^ i) x₀⌋, ?_⟩
  have hfix : (H ^ k) ((H ^ i) a) = (H ^ i) a + ((⌊(H ^ j) x₀⌋ - ⌊(H ^ i) x₀⌋ : ℤ) : ℝ) := by
    have e : (H ^ k) ((H ^ i) a) = (H ^ j) a := by
      rw [hk, pow_add, Homeomorph.mul_apply]
    rw [e]
    rw [hα_def, hα_def] at hαeq
    push_cast
    linarith
  let S : ℝ ≃ₜ ℝ :=
    (H ^ k).trans (Homeomorph.addRight (-((⌊(H ^ j) x₀⌋ - ⌊(H ^ i) x₀⌋ : ℤ) : ℝ)))
  have hSapp : ∀ x, S x = (H ^ k) x + -((⌊(H ^ j) x₀⌋ - ⌊(H ^ i) x₀⌋ : ℤ) : ℝ) := fun x ↦ rfl
  have hSmono : StrictMono S := fun u v huv ↦ by
    rw [hSapp, hSapp]
    have := hmonoN k huv
    linarith
  have hSg : ∀ x, g (S x) = g x := fun x ↦ by
    rw [hSapp, ← Int.cast_neg, hperZ, hgHn]
  have hSfix : S ((H ^ i) a) = (H ^ i) a := by
    rw [hSapp, hfix]
    ring
  intro x
  have hx := eq_self_of_fixed S hSmono hg hSg hno hSfix x
  rw [hSapp] at hx
  linarith

/-- Every homeomorphism of the circle `ℝ / ℤ` lifts to a homeomorphism of the line. -/
theorem exists_lift (T : UnitAddCircle ≃ₜ UnitAddCircle) :
    ∃ F : ℝ ≃ₜ ℝ, ∀ x : ℝ, ((F x : ℝ) : UnitAddCircle) = T (x : UnitAddCircle) := by
  have cov : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let π : C(ℝ, UnitAddCircle) := ⟨fun x ↦ (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩
  let f₁ : C(ℝ, UnitAddCircle) :=
    (⟨T, T.continuous⟩ : C(UnitAddCircle, UnitAddCircle)).comp π
  let f₂ : C(ℝ, UnitAddCircle) :=
    (⟨T.symm, T.symm.continuous⟩ : C(UnitAddCircle, UnitAddCircle)).comp π
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (T ((0 : ℝ) : UnitAddCircle))
  obtain ⟨F₁, ⟨-, hF₁⟩, -⟩ := cov.existsUnique_continuousMap_lifts f₁ 0 e₀ he₀
  have h1 : ∀ x, ((F₁ x : ℝ) : UnitAddCircle) = T (x : UnitAddCircle) := fun x ↦ congrFun hF₁ x
  have he₂ : ((0 : ℝ) : UnitAddCircle) = f₂ (F₁ 0) := by
    show ((0 : ℝ) : UnitAddCircle) = T.symm ((F₁ 0 : ℝ) : UnitAddCircle)
    rw [h1, T.symm_apply_apply]
  obtain ⟨F₂, ⟨hF₂0, hF₂⟩, -⟩ := cov.existsUnique_continuousMap_lifts f₂ (F₁ 0) 0 he₂
  have h2 : ∀ x, ((F₂ x : ℝ) : UnitAddCircle) = T.symm (x : UnitAddCircle) := fun x ↦
    congrFun hF₂ x
  have hleft : ∀ x, F₂ (F₁ x) = x := by
    have h := cov.eq_of_comp_eq (g₁ := fun x ↦ F₂ (F₁ x)) (g₂ := id)
      (F₂.continuous.comp F₁.continuous) continuous_id
      (by
        funext x
        show ((F₂ (F₁ x) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
        rw [h2, h1, T.symm_apply_apply]) 0 hF₂0
    exact fun x ↦ congrFun h x
  have hright : ∀ x, F₁ (F₂ x) = x := by
    have h := cov.eq_of_comp_eq (g₁ := fun x ↦ F₁ (F₂ x)) (g₂ := id)
      (F₁.continuous.comp F₂.continuous) continuous_id
      (by
        funext x
        show ((F₁ (F₂ x) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
        rw [h1, h2, T.apply_symm_apply]) (F₁ 0) (by
        show F₁ (F₂ (F₁ 0)) = F₁ 0
        rw [hF₂0])
    exact fun x ↦ congrFun h x
  exact ⟨⟨⟨F₁, F₂, hleft, hright⟩, F₁.continuous, F₂.continuous⟩, h1⟩

/-- If a continuous function `f` on the circle is not constant on any nonempty open set, then every
homeomorphism of the circle preserving `f` has finite order. -/
theorem exists_pow_eq_one {f : C(UnitAddCircle, ℝ)}
    (hno : ∀ U : Set UnitAddCircle, IsOpen U → U.Nonempty → ∃ q ∈ U, ∃ q' ∈ U, f q ≠ f q')
    (T : UnitAddCircle ≃ₜ UnitAddCircle) (hT : ∀ q, f (T q) = f q) :
    ∃ k : ℕ, 0 < k ∧ T ^ k = 1 := by
  obtain ⟨F, hF⟩ := exists_lift T
  let g : ℝ → ℝ := fun x ↦ f (x : UnitAddCircle)
  have hg_def : ∀ x, g x = f (x : UnitAddCircle) := fun x ↦ rfl
  have hg : Continuous g := f.continuous.comp (AddCircle.continuous_mk' 1)
  have hper : ∀ x, g (x + 1) = g x := fun x ↦ by
    rw [hg_def, hg_def, AddCircle.coe_add_period]
  have hnoI : NoLevelInterval g := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, q', hq', hne⟩ := hno ((↑) '' Ioo a b)
      (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo) ((nonempty_Ioo.2 hab).image _)
    obtain ⟨z, hz, rfl⟩ := hq
    obtain ⟨z', hz', rfl⟩ := hq'
    exact hne ((hcon z (Ioo_subset_Icc_self hz)).trans (hcon z' (Ioo_subset_Icc_self hz')).symm)
  let H : ℝ ≃ₜ ℝ := F * F
  have hHapp : ∀ x, H x = F (F x) := fun x ↦ rfl
  have hHmono : StrictMono H := by
    have hc : ⇑H = ⇑F ∘ ⇑F := rfl
    rw [hc]
    rcases F.continuous.strictMono_of_inj F.injective with h | h
    · exact h.comp h
    · exact h.comp h
  have hgH : ∀ x, g (H x) = g x := fun x ↦ by
    rw [hg_def, hg_def, hHapp, hF, hF, hT, hT]
  obtain ⟨k, hk, p, hp⟩ := exists_pow_eq_add_int hg hper hnoI H hHmono hgH
  refine ⟨2 * k, by omega, ?_⟩
  have hpow : ∀ (n : ℕ) (x : ℝ),
      (((H ^ n) x : ℝ) : UnitAddCircle) = (T ^ (2 * n)) (x : UnitAddCircle) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [e, pow_succ' H, pow_succ' T, pow_succ' T, Homeomorph.mul_apply, Homeomorph.mul_apply,
        Homeomorph.mul_apply, Homeomorph.mul_apply, hF, hF, ih]
  ext q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  show (T ^ (2 * k)) (x : UnitAddCircle) = (x : UnitAddCircle)
  rw [← hpow, hp, AddCircle.coe_add]
  have hz : ((p : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨p, by simp⟩
  rw [hz, add_zero]

end Funktor.Open.P166
