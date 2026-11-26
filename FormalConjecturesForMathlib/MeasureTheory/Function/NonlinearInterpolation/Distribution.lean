/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Truncation and distribution estimates

For `t > 0` the continuous truncation `clamp t x = max (-t) (min x t)` splits `x` into a bounded
part and a part supported where `|x| > t`. With the Chebyshev inequality this bounds the
distribution function of `U x` for an operator `U` that is Lipschitz in `L^β` and bounded in `L^α`.

The small part is handled by two auxiliary lemmas: `meas_mul_le_rpow_neg_mul_rpow` (Chebyshev's
inequality at level `c * t` for a function with `‖f‖_p ≤ c * B`) and `eLpNorm_clamp_rpow_eq`
(the `p`-th power of `‖clamp t x‖_p` as a lintegral of `min |x| t ^ p`). The large part is
handled by `abs_sub_clamp_rpow_le` (the pointwise bound for `|x - clamp t x| ^ p`) and
`eLpNorm_sub_clamp_rpow_le` (its integrated form for `‖x - clamp t x‖_p ^ p`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.NonlinearInterpolation

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Continuous truncation at height `t`. -/
def clamp (t : ℝ) (x : Ω → ℝ) : Ω → ℝ := fun ω ↦ max (-t) (min (x ω) t)

lemma abs_clamp {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : |max (-t) (min y t)| = min |y| t := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (le_max_of_le_right (le_min hy ht)),
      max_eq_right (by linarith [le_min hy ht])]
  · rw [abs_of_nonpos hy, min_eq_left (by linarith : y ≤ t)]
    rcases le_total (-t) y with h | h
    · rw [max_eq_right h, abs_of_nonpos hy, min_eq_left (by linarith)]
    · rw [max_eq_left h, abs_neg, abs_of_nonneg ht, min_eq_right (by linarith)]

lemma abs_sub_clamp_le {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |y - max (-t) (min y t)| ≤ (Iio |y|).indicator (fun _ ↦ |y|) t := by
  by_cases hty : t < |y|
  · rw [indicator_of_mem (show t ∈ Iio |y| from hty)]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at hty ⊢
      rw [min_eq_right hty.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos hy] at hty ⊢
      rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [indicator_of_notMem (show t ∉ Iio |y| from hty)]
    rw [not_lt] at hty
    have h1 : -t ≤ y := by linarith [neg_abs_le y]
    have h2 : y ≤ t := (le_abs_self y).trans hty
    rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]

lemma aestronglyMeasurable_clamp {x : Ω → ℝ} (hx : AEStronglyMeasurable x ν) (t : ℝ) :
    AEStronglyMeasurable (clamp t x) ν :=
  (continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable hx

lemma memLp_clamp [IsFiniteMeasure ν] {x : Ω → ℝ} (hx : AEStronglyMeasurable x ν) {t : ℝ}
    (ht : 0 ≤ t) (p : ℝ≥0∞) : MemLp (clamp t x) p ν :=
  MemLp.of_bound (aestronglyMeasurable_clamp hx t) t (.of_forall fun ω ↦ by
    simp only [clamp, Real.norm_eq_abs, abs_clamp ht]; exact min_le_right _ _)

/-- Chebyshev's inequality in the form used below. -/
lemma meas_le_rpow_neg_mul {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) :
    ν {ω | ENNReal.ofReal t ≤ ‖f ω‖ₑ} ≤
      ENNReal.ofReal (t ^ (-p.toReal)) * ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂ν := by
  have h := mul_meas_ge_le_pow_eLpNorm' (μ := ν) hp0 hp hf (ENNReal.ofReal t)
  rw [eLpNorm_eq_eLpNorm' hp0 hp, ← lintegral_rpow_enorm_eq_rpow_eLpNorm'
    (ENNReal.toReal_pos hp0 hp)] at h
  have hε0 : ENNReal.ofReal t ^ p.toReal ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, ht, ENNReal.toReal_pos hp0 hp]
  have hεt : ENNReal.ofReal t ^ p.toReal ≠ ∞ := by
    simp [ENNReal.rpow_eq_top_iff, ENNReal.toReal_pos hp0 hp]
  rw [← ENNReal.ofReal_rpow_of_pos ht, ENNReal.rpow_neg]
  calc ν {ω | ENNReal.ofReal t ≤ ‖f ω‖ₑ}
      = (ENNReal.ofReal t ^ p.toReal)⁻¹ * (ENNReal.ofReal t ^ p.toReal *
          ν {ω | ENNReal.ofReal t ≤ ‖f ω‖ₑ}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 hεt, one_mul]
    _ ≤ _ := by gcongr

lemma enorm_rpow_eq {y p : ℝ} (hp : 0 ≤ p) : ‖y‖ₑ ^ p = ENNReal.ofReal (|y| ^ p) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

/-- The level set of `U x` splits along `U x = (U x - U (clamp t x)) + U (clamp t x)`. -/
lemma meas_lt_div_le (U : (Ω → ℝ) → (Ω → ℝ)) (x : Ω → ℝ) (K : ℝ) {t : ℝ} :
    ν {ω | t < ‖U x ω‖ / (K + 1)} ≤ ν {ω | ENNReal.ofReal t ≤ ‖U x ω - U (clamp t x) ω‖ₑ} +
      ν {ω | K * t < ‖U (clamp t x) ω‖} := by
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn hω
  have hK : 0 < K + 1 := by
    by_contra h
    have : ‖U x ω‖ / (K + 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by linarith)
    have h0 : ‖U x ω - U (clamp t x) ω‖ₑ < ENNReal.ofReal t := hn.1
    have : 0 < t := by
      by_contra ht; rw [ENNReal.ofReal_of_nonpos (by linarith)] at h0; exact absurd h0 (by simp)
    linarith
  rw [lt_div_iff₀ hK] at hω
  have h1 : ‖U x ω - U (clamp t x) ω‖ < t := by
    have := hn.1
    rw [← ofReal_norm] at this
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp this
  have h2 := norm_le_norm_sub_add (U x ω) (U (clamp t x) ω)
  nlinarith [hn.2]

/- ### Auxiliary lemmas for the small part -/

/-- Chebyshev's inequality at level `c * t` for a function whose `L^p` seminorm is at most
`c * B`: the factor `c ^ p` cancels. -/
lemma meas_mul_le_rpow_neg_mul_rpow {f : Ω → ℝ} (hf : AEStronglyMeasurable f ν) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) {c : ℝ≥0} (hc : c ≠ 0) {B : ℝ≥0∞}
    (hfB : eLpNorm f p ν ≤ c * B) :
    ν {ω | ENNReal.ofReal (c * t) ≤ ‖f ω‖ₑ} ≤ ENNReal.ofReal (t ^ (-p.toReal)) * B ^ p.toReal := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h := (mul_meas_ge_le_pow_eLpNorm' (μ := ν) hp0 hp hf (ENNReal.ofReal (c * t))).trans
    (ENNReal.rpow_le_rpow hfB hp'.le)
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.mul_rpow_of_nonneg _ _
    hp'.le, ENNReal.mul_rpow_of_nonneg _ _ hp'.le, mul_assoc] at h
  have h' := (ENNReal.mul_le_mul_iff_right (by simp [ENNReal.rpow_eq_zero_iff, hc, hp'])
    (by simp [ENNReal.rpow_eq_top_iff, hp'.le])).mp h
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_rpow_of_pos ht,
    ENNReal.rpow_neg]
  exact (ENNReal.mul_le_iff_le_inv (by simp [ENNReal.rpow_eq_zero_iff, ht, hp'])
    (by simp [ENNReal.rpow_eq_top_iff, hp'])).mp h'

/-- The `p`-th power of the `L^p` seminorm of the truncation `clamp t x` is the lintegral of
`min |x| t ^ p`. -/
lemma eLpNorm_clamp_rpow_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    eLpNorm (clamp t x) p ν ^ p.toReal = ∫⁻ ω, ENNReal.ofReal (min |x ω| t ^ p.toReal) ∂ν := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_eLpNorm' hp0 hp, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp']
  exact lintegral_congr fun ω ↦ by rw [enorm_rpow_eq hp'.le, clamp, abs_clamp ht]

/- ### Auxiliary lemmas for the large part -/

/-- The `p`-th power of the truncation error `|y - clamp_t y|` is at most `|y| ^ p` where
`t < |y|`, and vanishes elsewhere. -/
lemma abs_sub_clamp_rpow_le {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (y : ℝ) :
    |y - max (-t) (min y t)| ^ p ≤ (Iio |y|).indicator (fun _ ↦ |y| ^ p) t := by
  have h := abs_sub_clamp_le ht y
  by_cases hy : t ∈ Iio |y|
  · rw [indicator_of_mem hy] at h ⊢
    exact Real.rpow_le_rpow (abs_nonneg _) h hp.le
  · rw [indicator_of_notMem hy] at h ⊢
    rw [le_antisymm h (abs_nonneg _), Real.zero_rpow hp.ne']

/-- The `p`-th power of the `L^p` seminorm of the truncation error `x - clamp t x` is at most the
lintegral of `|x| ^ p` over the set where `t < |x|`. -/
lemma eLpNorm_sub_clamp_rpow_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (x : Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    eLpNorm (x - clamp t x) p ν ^ p.toReal ≤
      ∫⁻ ω, (Iio |x ω|).indicator (fun _ ↦ ENNReal.ofReal (|x ω| ^ p.toReal)) t ∂ν := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_eLpNorm' hp0 hp, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp']
  refine lintegral_mono fun ω ↦ ?_
  rw [Pi.sub_apply, enorm_rpow_eq hp'.le]
  refine (ENNReal.ofReal_le_ofReal (abs_sub_clamp_rpow_le ht hp' (x ω))).trans_eq ?_
  by_cases hω : t ∈ Iio |x ω| <;> simp [indicator, hω]

variable [IsFiniteMeasure ν]

/-- The large part: Chebyshev in `L^β` and the Lipschitz condition. -/
lemma meas_large_le {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ : β ≠ ∞) (U : (Ω → ℝ) → (Ω → ℝ))
    (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν) (L : ℝ≥0)
    (hLip : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν)
    {x : Ω → ℝ} (hx : MemLp x β ν) {t : ℝ} (ht : 0 < t) :
    ν {ω | ENNReal.ofReal t ≤ ‖U x ω - U (clamp t x) ω‖ₑ} ≤
      ENNReal.ofReal (t ^ (-β.toReal)) * ((L : ℝ≥0∞) ^ β.toReal *
        ∫⁻ ω, (Iio |x ω|).indicator (fun _ ↦ ENNReal.ofReal (|x ω| ^ β.toReal)) t ∂ν) := by
  have hb : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβ
  have hx1 : MemLp (clamp t x) β ν := memLp_clamp hx.1 ht.le β
  refine (meas_le_rpow_neg_mul ((hUβ x hx).1.sub (hUβ _ hx1).1) hβ0 hβ ht).trans ?_
  gcongr
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hb, ← eLpNorm_eq_eLpNorm' hβ0 hβ]
  calc eLpNorm (fun ω ↦ U x ω - U (clamp t x) ω) β ν ^ β.toReal
      ≤ ((L : ℝ≥0∞) * eLpNorm (x - clamp t x) β ν) ^ β.toReal := by
        gcongr; exact hLip x _ hx hx1
    _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hb.le]
        gcongr
        exact eLpNorm_sub_clamp_rpow_le hβ0 hβ x ht.le

/-- The small part for finite `α`: Chebyshev in `L^α` and the bound `‖U y‖_α ≤ M ‖y‖_α`. -/
lemma meas_small_le {α : ℝ≥0∞} (hα0 : α ≠ 0) (hα : α ≠ ∞) (U : (Ω → ℝ) → (Ω → ℝ)) (Mα : ℝ≥0)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν)
    {x : Ω → ℝ} (hx : AEStronglyMeasurable x ν) {t : ℝ} (ht : 0 < t) :
    ν {ω | ((Mα : ℝ) + 1) * t < ‖U (clamp t x) ω‖} ≤
      ENNReal.ofReal (t ^ (-α.toReal)) * ∫⁻ ω, ENNReal.ofReal (min |x ω| t ^ α.toReal) ∂ν := by
  set K : ℝ≥0 := Mα + 1
  have hx1 := hUα _ (memLp_clamp hx ht.le α)
  rw [← eLpNorm_clamp_rpow_eq hα0 hα x ht.le]
  refine (measure_mono fun ω hω ↦ ?_).trans (meas_mul_le_rpow_neg_mul_rpow hx1.1.1 hα0 hα ht
    (c := K) (by simp [K]) (hx1.2.trans (by gcongr; simp [K])))
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by push_cast [K]; exact hω.le)

/-- The small part for `α = ∞`: the level set is null. -/
lemma meas_small_top (U : (Ω → ℝ) → (Ω → ℝ)) (Mα : ℝ≥0)
    (hUα : ∀ x, MemLp x ∞ ν → MemLp (U x) ∞ ν ∧ eLpNorm (U x) ∞ ν ≤ Mα * eLpNorm x ∞ ν)
    {x : Ω → ℝ} (hx : AEStronglyMeasurable x ν) {t : ℝ} (ht : 0 < t) :
    ν {ω | ((Mα : ℝ) + 1) * t < ‖U (clamp t x) ω‖} = 0 := by
  have hx1 := hUα _ (memLp_clamp hx ht.le ∞)
  have hb : eLpNorm (clamp t x) ∞ ν ≤ ENNReal.ofReal t := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun ω ↦ ?_)
    rw [← ofReal_norm, Real.norm_eq_abs, clamp, abs_clamp ht.le]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hae := enorm_ae_le_eLpNormEssSup (U (clamp t x)) ν
  rw [← eLpNorm_exponent_top] at hae
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with ω hω
  simp only [not_lt]
  have h3 : ‖U (clamp t x) ω‖ₑ ≤ ENNReal.ofReal (Mα * t) := by
    refine hω.trans (hx1.2.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    gcongr
  rw [← ofReal_norm] at h3
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  nlinarith

end MeasureTheory.NonlinearInterpolation
