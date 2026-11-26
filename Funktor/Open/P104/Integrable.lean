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

/-!
# Scottish Book Problem 104 (Schauder), literal reading: integrability near the origin

The function `A⁷ = r^(-7/4)` is integrable on the square `[-1, 1]²` (hence on the unit disc) of the
plane `ℝ × ℝ`. Proof without polar coordinates: `r² ≥ x²` and `r² ≥ y²` give
`r^(-7/4) ≤ |x|^(-7/8) |y|^(-7/8)` off the axes, and `|t|^(-7/8)` is integrable on `[-1, 1]`.

* `integrableOn_A_pow_seven`: the statement;
* `ae_ne_zero`: almost every point of the plane lies off both axes;
* `measurable_A`: `A` is measurable.
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set

/-- `gg t = |t|^(-7/8)`, written as `(t²)^(-7/16)`. -/
noncomputable def gg (t : ℝ) : ℝ := (t ^ 2) ^ (-(7 / 16) : ℝ)

lemma gg_neg (t : ℝ) : gg (-t) = gg t := by unfold gg; rw [neg_sq]

lemma gg_of_pos {t : ℝ} (ht : 0 < t) : gg t = t ^ (-(7 / 8) : ℝ) := by
  unfold gg
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num

lemma gg_nonneg (t : ℝ) : 0 ≤ gg t := Real.rpow_nonneg (sq_nonneg t) _

lemma intervalIntegrable_gg_zero_one : IntervalIntegrable gg volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (r := -(7 / 8)) (a := 0) (b := 1) (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
  exact h.congr_fun (fun t ht ↦ (gg_of_pos ht.1).symm) measurableSet_Ioo

lemma integrableOn_gg : IntegrableOn gg (Icc (-1) 1) := by
  have h1 := intervalIntegrable_gg_zero_one
  have h2 : IntervalIntegrable gg volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simp only [gg_neg, neg_neg, neg_zero]
    exact h1.symm
  have h3 := h2.trans h1
  rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h3

lemma A_pow_seven_le {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : A x y ^ 7 ≤ gg x * gg y := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  have hs : 0 < s x y := by unfold s; positivity
  have e : A x y ^ 7 = s x y ^ (-(7 / 16) : ℝ) * s x y ^ (-(7 / 16) : ℝ) := by
    unfold A
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1; norm_num
  rw [e]
  unfold gg
  have h1 : s x y ^ (-(7 / 16) : ℝ) ≤ (x ^ 2) ^ (-(7 / 16) : ℝ) :=
    (Real.rpow_le_rpow_iff_of_neg hs hx2 (by norm_num)).2 (by unfold s; nlinarith)
  have h2 : s x y ^ (-(7 / 16) : ℝ) ≤ (y ^ 2) ^ (-(7 / 16) : ℝ) :=
    (Real.rpow_le_rpow_iff_of_neg hs hy2 (by norm_num)).2 (by unfold s; nlinarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hx2.le _)

/-- Almost every point of the plane lies off both coordinate axes. -/
lemma ae_ne_zero : ∀ᵐ z : ℝ × ℝ, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  have h1 : (volume : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' {0}) = 0 :=
    Measure.quasiMeasurePreserving_fst.preimage_null Real.volume_singleton
  have h2 : (volume : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' {0}) = 0 :=
    Measure.quasiMeasurePreserving_snd.preimage_null Real.volume_singleton
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro z hz
  simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hz
  exact hz

lemma measurable_A : Measurable (fun z : ℝ × ℝ ↦ A z.1 z.2) := by
  unfold A s
  exact (by fun_prop : Measurable fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2).pow_const _

/-- `A⁷ = r^(-7/4)` is integrable on the square `[-1, 1]²`. -/
theorem integrableOn_A_pow_seven :
    IntegrableOn (fun z : ℝ × ℝ ↦ A z.1 z.2 ^ 7) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  have hg := integrableOn_gg
  have hprod : IntegrableOn (fun z : ℝ × ℝ ↦ gg z.1 * gg z.2) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    unfold IntegrableOn at hg ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg.mul_prod hg
  refine hprod.mono' (measurable_A.pow_const 7).aestronglyMeasurable ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_ne_zero] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (A_nonneg _ _) 7)]
  exact A_pow_seven_le hz.1 hz.2

end Funktor.Open.P104
