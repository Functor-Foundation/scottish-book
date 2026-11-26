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
import Funktor.Open.P104.Deriv
import Funktor.Open.P104.Plane

/-!
# Scottish Book Problem 104 (Schauder), literal reading: integration by parts on the disc

Let `U` be a `C¹` function on the plane (given by continuous `U`, `P = ∂ₓU`, `Q = ∂_yU`) equal to
`y` on the unit circle. Then the divergence-free field `σ = (S1, S2)` is orthogonal to
`∇U - V` on the unit disc `D`:

`∫_D (S1 (P - V1) + S2 (Q - V2)) = 0` (`parts`).

No divergence theorem is used. The proof integrates along chords: for `y ≠ 0` the function
`x ↦ S1 (U - u₀)` is differentiable on the whole horizontal line (the origin is not on it), has
derivative `D1 (U - u₀) + S1 (P - V1)` and vanishes at both ends of the chord, so the integral of
the derivative over the chord is `0` (`chord_x`); Fubini gives `∫_D (D1 (U - u₀) + S1 (P - V1)) = 0`
(`integral_D_eq_zero_of_x`). Vertical chords give `∫_D (-D1 (U - u₀) + S2 (Q - V2)) = 0`, and
the two identities add up. Integrability on `D` comes from `|σ| ≤ 4 A + 8 A³`, `|V| ≤ A`,
`|D1| ≤ 4 A⁵ + 23 A⁷` and the integrability of `A⁷ = r^(-7/4)`.
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set

/- ### Chords of the unit disc -/

/-- Half of the length of the chord of the unit disc at height `y` (zero if `|y| ≥ 1`). -/
noncomputable def ch (y : ℝ) : ℝ := √(1 - y ^ 2)

lemma ch_nonneg (y : ℝ) : 0 ≤ ch y := Real.sqrt_nonneg _

lemma s_lt_one_iff_x (x y : ℝ) : s x y < 1 ↔ x ∈ Ioo (-ch y) (ch y) := by
  unfold s ch
  rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg x), sq_abs]
  constructor <;> intro h <;> linarith

lemma s_lt_one_iff_y (x y : ℝ) : s x y < 1 ↔ y ∈ Ioo (-ch x) (ch x) := by
  unfold s ch
  rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg y), sq_abs]
  constructor <;> intro h <;> linarith

lemma ch_sq {y : ℝ} (h : y ^ 2 < 1) : ch y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)

lemma ch_of_one_le {y : ℝ} (h : 1 ≤ y ^ 2) : ch y = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)

lemma ae_real_ne_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  simp

/-- Fubini along horizontal chords: if the integral of `G` over every horizontal chord not through
the origin vanishes, then `∫_D G = 0`. -/
lemma integral_D_eq_zero_of_x {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G D)
    (h : ∀ y, y ≠ 0 → ∫ x in (-ch y)..(ch y), G (x, y) = 0) : ∫ z in D, G z = 0 := by
  have hi : Integrable (D.indicator G) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_D).2 hG
  rw [← integral_indicator measurableSet_D, Measure.volume_eq_prod, integral_prod_symm _ hi]
  have h0 : ∀ᵐ y : ℝ, ∫ x, D.indicator G (x, y) = 0 := by
    filter_upwards [ae_real_ne_zero] with y hy
    have e : (fun x ↦ D.indicator G (x, y)) =
        (Ioo (-ch y) (ch y)).indicator (fun x ↦ G (x, y)) := by
      funext x
      by_cases hx : s x y < 1
      · rw [indicator_of_mem (show (x, y) ∈ D from hx),
          indicator_of_mem ((s_lt_one_iff_x x y).1 hx)]
      · rw [indicator_of_notMem (show (x, y) ∉ D from hx),
          indicator_of_notMem (fun h' ↦ hx ((s_lt_one_iff_x x y).2 h'))]
    rw [e, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by have := ch_nonneg y; linarith)]
    exact h y hy
  rw [integral_congr_ae h0]
  simp

/-- Fubini along vertical chords. -/
lemma integral_D_eq_zero_of_y {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G D)
    (h : ∀ x, x ≠ 0 → ∫ y in (-ch x)..(ch x), G (x, y) = 0) : ∫ z in D, G z = 0 := by
  have hi : Integrable (D.indicator G) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_D).2 hG
  rw [← integral_indicator measurableSet_D, Measure.volume_eq_prod, integral_prod _ hi]
  have h0 : ∀ᵐ x : ℝ, ∫ y, D.indicator G (x, y) = 0 := by
    filter_upwards [ae_real_ne_zero] with x hx
    have e : (fun y ↦ D.indicator G (x, y)) =
        (Ioo (-ch x) (ch x)).indicator (fun y ↦ G (x, y)) := by
      funext y
      by_cases hy : s x y < 1
      · rw [indicator_of_mem (show (x, y) ∈ D from hy),
          indicator_of_mem ((s_lt_one_iff_y x y).1 hy)]
      · rw [indicator_of_notMem (show (x, y) ∉ D from hy),
          indicator_of_notMem (fun h' ↦ hy ((s_lt_one_iff_y x y).2 h'))]
    rw [e, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by have := ch_nonneg x; linarith)]
    exact h x hx
  rw [integral_congr_ae h0]
  simp

/- ### Continuity of the fields along lines that miss the origin -/

lemma continuous_A_x {y : ℝ} (hy : y ≠ 0) : Continuous fun x ↦ A x y := by
  unfold A s
  exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + y ^ 2).rpow_const
    fun x ↦ Or.inl (by positivity)

lemma continuous_A_y {x : ℝ} (hx : x ≠ 0) : Continuous fun y ↦ A x y := by
  unfold A s
  exact (by fun_prop : Continuous fun y : ℝ ↦ x ^ 2 + y ^ 2).rpow_const
    fun y ↦ Or.inl (by positivity)

/- ### The integral over one chord -/

/-- Horizontal chords: `∫ (D1 (U - u₀) + S1 (P - V1)) dx = 0`. -/
lemma chord_x {U P : ℝ × ℝ → ℝ} (hU : Continuous U) (hP : Continuous P)
    (hx : ∀ x y, HasDerivAt (fun t ↦ U (t, y)) (P (x, y)) x)
    (hb : ∀ z : ℝ × ℝ, s z.1 z.2 = 1 → U z = z.2) {y : ℝ} (hy : y ≠ 0) :
    ∫ x in (-ch y)..(ch y),
      (D1 x y * (U (x, y) - u₀ x y) + S1 x y * (P (x, y) - V1 x y)) = 0 := by
  rcases le_or_gt 1 (y ^ 2) with h1 | h1
  · rw [ch_of_one_le h1]; simp
  have hs : ∀ x, 0 < s x y := fun x ↦ by unfold s; positivity
  have hd : ∀ x ∈ uIcc (-ch y) (ch y), HasDerivAt (fun t ↦ S1 t y * (U (t, y) - u₀ t y))
      (D1 x y * (U (x, y) - u₀ x y) + S1 x y * (P (x, y) - V1 x y)) x := fun x _ ↦ by
    have h := (hasDerivAt_S1_x (hs x)).mul ((hx x y).sub (hasDerivAt_u₀_x (hs x)))
    exact h
  have hA := continuous_A_x hy
  have hc : Continuous fun x ↦
      D1 x y * (U (x, y) - u₀ x y) + S1 x y * (P (x, y) - V1 x y) := by
    unfold D1 u₀ S1 V1 g1 v1 ξ η
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have e1 : s (ch y) y = 1 := by unfold s; rw [ch_sq h1]; ring
  have e2 : s (-ch y) y = 1 := by unfold s; rw [neg_sq, ch_sq h1]; ring
  have b1 := hb (ch y, y) e1
  have b2 := hb (-ch y, y) e2
  simp only at b1 b2
  rw [b1, b2, u₀_of_s_eq_one e1, u₀_of_s_eq_one e2]
  simp

/-- Vertical chords: `∫ (-D1 (U - u₀) + S2 (Q - V2)) dy = 0`. -/
lemma chord_y {U Q : ℝ × ℝ → ℝ} (hU : Continuous U) (hQ : Continuous Q)
    (hy : ∀ x y, HasDerivAt (fun t ↦ U (x, t)) (Q (x, y)) y)
    (hb : ∀ z : ℝ × ℝ, s z.1 z.2 = 1 → U z = z.2) {x : ℝ} (hx : x ≠ 0) :
    ∫ y in (-ch x)..(ch x),
      (-D1 x y * (U (x, y) - u₀ x y) + S2 x y * (Q (x, y) - V2 x y)) = 0 := by
  rcases le_or_gt 1 (x ^ 2) with h1 | h1
  · rw [ch_of_one_le h1]; simp
  have hs : ∀ y, 0 < s x y := fun y ↦ by unfold s; positivity
  have hd : ∀ y ∈ uIcc (-ch x) (ch x), HasDerivAt (fun t ↦ S2 x t * (U (x, t) - u₀ x t))
      (-D1 x y * (U (x, y) - u₀ x y) + S2 x y * (Q (x, y) - V2 x y)) y := fun y _ ↦ by
    have h := (hasDerivAt_S2_y (hs y)).mul ((hy x y).sub (hasDerivAt_u₀_y (hs y)))
    exact h
  have hA := continuous_A_y hx
  have hc : Continuous fun y ↦
      -D1 x y * (U (x, y) - u₀ x y) + S2 x y * (Q (x, y) - V2 x y) := by
    unfold D1 u₀ S2 V2 g2 v2 ξ η
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have e1 : s x (ch x) = 1 := by unfold s; rw [ch_sq h1]; ring
  have e2 : s x (-ch x) = 1 := by unfold s; rw [neg_sq, ch_sq h1]; ring
  have b1 := hb (x, ch x) e1
  have b2 := hb (x, -ch x) e2
  simp only at b1 b2
  rw [b1, b2, u₀_of_s_eq_one e1, u₀_of_s_eq_one e2]
  simp

/- ### Measurability and bounds of the fields -/

lemma measurable_S1 : Measurable fun z : ℝ × ℝ ↦ S1 z.1 z.2 := by
  have hA := measurable_A
  unfold S1 g1 ξ η
  fun_prop

lemma measurable_S2 : Measurable fun z : ℝ × ℝ ↦ S2 z.1 z.2 := by
  have hA := measurable_A
  unfold S2 g2 ξ η
  fun_prop

lemma measurable_V1 : Measurable fun z : ℝ × ℝ ↦ V1 z.1 z.2 := by
  have hA := measurable_A
  unfold V1 v1 ξ η
  fun_prop

lemma measurable_V2 : Measurable fun z : ℝ × ℝ ↦ V2 z.1 z.2 := by
  have hA := measurable_A
  unfold V2 v2 ξ η
  fun_prop

lemma measurable_D1 : Measurable fun z : ℝ × ℝ ↦ D1 z.1 z.2 := by
  have hA := measurable_A
  unfold D1
  fun_prop

lemma measurable_u₀ : Measurable fun z : ℝ × ℝ ↦ u₀ z.1 z.2 := by
  have hA := measurable_A
  unfold u₀
  fun_prop

/-- `A^k ≤ 1 + A⁷` for `k ≤ 7`. -/
lemma A_pow_le (x y : ℝ) {k : ℕ} (hk : k ≤ 7) : A x y ^ k ≤ 1 + A x y ^ 7 := by
  have hA := A_nonneg x y
  rcases le_total (A x y) 1 with h | h
  · have h1 : A x y ^ k ≤ 1 := pow_le_one₀ hA h
    have h2 := pow_nonneg hA 7
    linarith
  · have h1 : A x y ^ k ≤ A x y ^ 7 := pow_le_pow_right₀ h hk
    linarith

lemma S1_abs_le (x y : ℝ) : |S1 x y| ≤ 4 * A x y + 8 * A x y ^ 3 := by
  have hA := A_nonneg x y
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have := S_sq_le x y
  nlinarith [sq_nonneg (S2 x y)]

lemma S2_abs_le (x y : ℝ) : |S2 x y| ≤ 4 * A x y + 8 * A x y ^ 3 := by
  have hA := A_nonneg x y
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have := S_sq_le x y
  nlinarith [sq_nonneg (S1 x y)]

lemma V1_abs_le (x y : ℝ) : |V1 x y| ≤ A x y := by
  refine abs_le_of_sq_le_sq ?_ (A_nonneg x y)
  have := V_sq_le x y
  nlinarith [sq_nonneg (V2 x y)]

lemma V2_abs_le (x y : ℝ) : |V2 x y| ≤ A x y := by
  refine abs_le_of_sq_le_sq ?_ (A_nonneg x y)
  have := V_sq_le x y
  nlinarith [sq_nonneg (V1 x y)]

lemma S1_abs_le' (x y : ℝ) : |S1 x y| ≤ 12 * (1 + A x y ^ 7) := by
  have h1 := A_pow_le x y (k := 1) (by norm_num)
  have h3 := A_pow_le x y (k := 3) (by norm_num)
  have := S1_abs_le x y
  rw [pow_one] at h1
  linarith

lemma S2_abs_le' (x y : ℝ) : |S2 x y| ≤ 12 * (1 + A x y ^ 7) := by
  have h1 := A_pow_le x y (k := 1) (by norm_num)
  have h3 := A_pow_le x y (k := 3) (by norm_num)
  have := S2_abs_le x y
  rw [pow_one] at h1
  linarith

lemma D1_abs_le' (x y : ℝ) : |D1 x y| ≤ 27 * (1 + A x y ^ 7) := by
  have h5 := A_pow_le x y (k := 5) (by norm_num)
  have h7 := pow_nonneg (A_nonneg x y) 7
  have := D1_abs_le x y
  linarith

lemma SV1_abs_le (x y : ℝ) : |S1 x y * V1 x y| ≤ 12 * (1 + A x y ^ 7) := by
  have hA := A_nonneg x y
  have h2 := A_pow_le x y (k := 2) (by norm_num)
  have h4 := A_pow_le x y (k := 4) (by norm_num)
  rw [abs_mul]
  calc |S1 x y| * |V1 x y| ≤ (4 * A x y + 8 * A x y ^ 3) * A x y :=
        mul_le_mul (S1_abs_le x y) (V1_abs_le x y) (abs_nonneg _) (by positivity)
    _ = 4 * A x y ^ 2 + 8 * A x y ^ 4 := by ring
    _ ≤ 12 * (1 + A x y ^ 7) := by linarith

lemma SV2_abs_le (x y : ℝ) : |S2 x y * V2 x y| ≤ 12 * (1 + A x y ^ 7) := by
  have hA := A_nonneg x y
  have h2 := A_pow_le x y (k := 2) (by norm_num)
  have h4 := A_pow_le x y (k := 4) (by norm_num)
  rw [abs_mul]
  calc |S2 x y| * |V2 x y| ≤ (4 * A x y + 8 * A x y ^ 3) * A x y :=
        mul_le_mul (S2_abs_le x y) (V2_abs_le x y) (abs_nonneg _) (by positivity)
    _ = 4 * A x y ^ 2 + 8 * A x y ^ 4 := by ring
    _ ≤ 12 * (1 + A x y ^ 7) := by linarith

/- ### Integrability on the disc -/

lemma integrableOn_one_add_A_pow_seven :
    IntegrableOn (fun z : ℝ × ℝ ↦ 1 + A z.1 z.2 ^ 7) D := by
  have h1 : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) D :=
    ((continuous_const.continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set D_subset_square
  exact h1.add integrableOn_A_pow_seven_D

/-- A measurable function bounded by `C (1 + A⁷)` on the disc is integrable there. -/
lemma integrableOn_of_le {G : ℝ × ℝ → ℝ} (hG : Measurable G) {C : ℝ}
    (h : ∀ z ∈ D, |G z| ≤ C * (1 + A z.1 z.2 ^ 7)) : IntegrableOn G D :=
  Integrable.mono' (integrableOn_one_add_A_pow_seven.const_mul C) hG.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_D).2 (ae_of_all _ fun z hz ↦ by
      rw [Real.norm_eq_abs]; exact h z hz))

/-- The product of a field bounded by `C (1 + A⁷)` and a bounded function is integrable on the
disc. -/
lemma integrableOn_mul {F G : ℝ × ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) {C M : ℝ}
    (hFb : ∀ z ∈ D, |F z| ≤ C * (1 + A z.1 z.2 ^ 7)) (hGb : ∀ z ∈ D, |G z| ≤ M) :
    IntegrableOn (fun z ↦ F z * G z) D := by
  refine integrableOn_of_le (hF.mul hG) (C := C * M) fun z hz ↦ ?_
  rw [abs_mul]
  calc |F z| * |G z| ≤ C * (1 + A z.1 z.2 ^ 7) * M :=
        mul_le_mul (hFb z hz) (hGb z hz) (abs_nonneg _) ((abs_nonneg _).trans (hFb z hz))
    _ = C * M * (1 + A z.1 z.2 ^ 7) := by ring

/-- A continuous function is bounded on the unit disc. -/
lemma exists_bound_D {U : ℝ × ℝ → ℝ} (hU : Continuous U) : ∃ M, ∀ z ∈ D, |U z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hU.continuousOn
  exact ⟨M, fun z hz ↦ by simpa using hM z (D_subset_square hz)⟩

lemma u₀_abs_le_one {z : ℝ × ℝ} (hz : z ∈ D) : |u₀ z.1 z.2| ≤ 1 := by
  have h : s z.1 z.2 < 1 := hz
  have := u₀_sq_le_one h.le
  exact abs_le_of_sq_le_sq (by simpa using this) zero_le_one

/-- `D1 (U - u₀)` is integrable on the disc. -/
lemma integrableOn_D1_mul {U : ℝ × ℝ → ℝ} (hU : Continuous U) :
    IntegrableOn (fun z ↦ D1 z.1 z.2 * (U z - u₀ z.1 z.2)) D := by
  obtain ⟨M, hM⟩ := exists_bound_D hU
  refine integrableOn_mul measurable_D1 (hU.measurable.sub measurable_u₀) (C := 27) (M := M + 1)
    (fun z _ ↦ D1_abs_le' z.1 z.2) fun z hz ↦ ?_
  have h1 := hM z hz
  have h2 := u₀_abs_le_one hz
  have h3 := abs_sub (U z) (u₀ z.1 z.2)
  linarith

/-- `S1 (P - V1)` is integrable on the disc. -/
lemma integrableOn_S1_mul {P : ℝ × ℝ → ℝ} (hP : Continuous P) :
    IntegrableOn (fun z ↦ S1 z.1 z.2 * (P z - V1 z.1 z.2)) D := by
  obtain ⟨M, hM⟩ := exists_bound_D hP
  have h1 : IntegrableOn (fun z ↦ S1 z.1 z.2 * P z) D :=
    integrableOn_mul measurable_S1 hP.measurable (C := 12) (fun z _ ↦ S1_abs_le' z.1 z.2) hM
  have h2 : IntegrableOn (fun z : ℝ × ℝ ↦ S1 z.1 z.2 * V1 z.1 z.2) D :=
    integrableOn_of_le (measurable_S1.mul measurable_V1) (C := 12)
      fun z _ ↦ SV1_abs_le z.1 z.2
  have h3 := h1.sub h2
  refine h3.congr_fun (fun z _ ↦ ?_) measurableSet_D
  simp only [Pi.sub_apply]
  ring

/-- `S2 (Q - V2)` is integrable on the disc. -/
lemma integrableOn_S2_mul {Q : ℝ × ℝ → ℝ} (hQ : Continuous Q) :
    IntegrableOn (fun z ↦ S2 z.1 z.2 * (Q z - V2 z.1 z.2)) D := by
  obtain ⟨M, hM⟩ := exists_bound_D hQ
  have h1 : IntegrableOn (fun z ↦ S2 z.1 z.2 * Q z) D :=
    integrableOn_mul measurable_S2 hQ.measurable (C := 12) (fun z _ ↦ S2_abs_le' z.1 z.2) hM
  have h2 : IntegrableOn (fun z : ℝ × ℝ ↦ S2 z.1 z.2 * V2 z.1 z.2) D :=
    integrableOn_of_le (measurable_S2.mul measurable_V2) (C := 12)
      fun z _ ↦ SV2_abs_le z.1 z.2
  have h3 := h1.sub h2
  refine h3.congr_fun (fun z _ ↦ ?_) measurableSet_D
  simp only [Pi.sub_apply]
  ring

/- ### Integration by parts on the disc -/

/-- **Integration by parts on the disc.** If `U` is `C¹` on the plane with partial derivatives
`P`, `Q` and `U = y` on the unit circle, then `∫_D ⟨σ, ∇U - V⟩ = 0`. -/
theorem parts {U P Q : ℝ × ℝ → ℝ} (hU : Continuous U) (hP : Continuous P) (hQ : Continuous Q)
    (hx : ∀ x y, HasDerivAt (fun t ↦ U (t, y)) (P (x, y)) x)
    (hy : ∀ x y, HasDerivAt (fun t ↦ U (x, t)) (Q (x, y)) y)
    (hb : ∀ z : ℝ × ℝ, s z.1 z.2 = 1 → U z = z.2) :
    ∫ z in D, (S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) = 0 := by
  have i0 := integrableOn_D1_mul hU
  have i1 := integrableOn_S1_mul hP
  have i2 := integrableOn_S2_mul hQ
  have e1 : ∫ z in D, (D1 z.1 z.2 * (U z - u₀ z.1 z.2) + S1 z.1 z.2 * (P z - V1 z.1 z.2)) = 0 :=
    integral_D_eq_zero_of_x (i0.add i1) fun y hy0 ↦ chord_x hU hP hx hb hy0
  have e2 : ∫ z in D,
      (-D1 z.1 z.2 * (U z - u₀ z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) = 0 := by
    refine integral_D_eq_zero_of_y ?_ fun x hx0 ↦ chord_y hU hQ hy hb hx0
    refine (i0.neg.add i2).congr_fun (fun z _ ↦ ?_) measurableSet_D
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  have e3 : ∫ z in D, (D1 z.1 z.2 * (U z - u₀ z.1 z.2)) = -∫ z in D,
      (S1 z.1 z.2 * (P z - V1 z.1 z.2)) := by
    have := integral_add i0 i1
    linarith
  have e4 : ∫ z in D, (S2 z.1 z.2 * (Q z - V2 z.1 z.2)) = ∫ z in D,
      (D1 z.1 z.2 * (U z - u₀ z.1 z.2)) := by
    have h := integral_add i0.neg i2
    simp only [Pi.neg_apply] at h
    have hn : ∫ z in D, -(D1 z.1 z.2 * (U z - u₀ z.1 z.2)) =
        -∫ z in D, (D1 z.1 z.2 * (U z - u₀ z.1 z.2)) := integral_neg _
    have hc : ∫ z in D, (-(D1 z.1 z.2 * (U z - u₀ z.1 z.2)) +
        S2 z.1 z.2 * (Q z - V2 z.1 z.2)) = 0 := by
      rw [← e2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only
      ring
    linarith
  rw [integral_add i1 i2, e4, e3]
  ring

/-- The integrand of `parts` is integrable on the disc. -/
theorem integrableOn_parts {P Q : ℝ × ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    IntegrableOn (fun z ↦ S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) D :=
  (integrableOn_S1_mul hP).add (integrableOn_S2_mul hQ)

end Funktor.Open.P104
