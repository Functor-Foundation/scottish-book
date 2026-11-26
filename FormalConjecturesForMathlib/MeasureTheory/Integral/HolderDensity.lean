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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality against a probability density

* `MeasureTheory.enorm_integral_mul_rpow_le`: if `k ≥ 0` and `∫ k dμ = 1`, then
  `‖∫ v k dμ‖ᵖ ≤ ∫ ‖v‖ᵖ k dμ` for conjugate exponents `p, q` (Jensen's inequality for `t ↦ tᵖ`
  against the probability measure `k dμ`, proved by Hölder's inequality).

Auxiliary statements:

* `ENNReal.lintegral_mul_le_Lp_mul_Lq_weight`: Hölder's inequality with a weight `K`,
  `∫⁻ f K dμ ≤ (∫⁻ fᵖ K dμ)^(1/p) (∫⁻ K dμ)^(1/q)`.
* `ENNReal.lintegral_mul_rpow_le_of_lintegral_eq_one`: Jensen's inequality for `t ↦ tᵖ` against a
  density `K` with `∫⁻ K dμ = 1`, `(∫⁻ f K dμ)ᵖ ≤ ∫⁻ fᵖ K dμ`.
* `MeasureTheory.enorm_integral_mul_le_lintegral_enorm_mul`: `‖∫ v k dμ‖ₑ ≤ ∫⁻ ‖v‖ₑ k dμ` for
  `k ≥ 0`.
-/

@[expose] public section

open ENNReal

open MeasureTheory

namespace ENNReal

variable {α : Type*} [MeasurableSpace α]

/- ### Hölder and Jensen against a weight -/

/-- **Hölder's inequality with a weight**: for conjugate exponents `p, q` and a weight `K`,
`∫⁻ f K dμ ≤ (∫⁻ fᵖ K dμ)^(1/p) (∫⁻ K dμ)^(1/q)`. -/
theorem lintegral_mul_le_Lp_mul_Lq_weight (μ : Measure α) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f K : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hK : AEMeasurable K μ) :
    ∫⁻ y, f y * K y ∂μ ≤ (∫⁻ y, f y ^ p * K y ∂μ) ^ (1 / p) * (∫⁻ y, K y ∂μ) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hK' : ∀ y, K y = K y ^ (1 / p) * K y ^ (1 / q) := fun y ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  have e0 : ∫⁻ y, f y * K y ∂μ =
      ∫⁻ y, ((fun y ↦ f y * K y ^ (1 / p)) * (fun y ↦ K y ^ (1 / q))) y ∂μ :=
    lintegral_congr fun y ↦ by
      simp only [Pi.mul_apply]
      rw [mul_assoc, ← hK']
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun y ↦ f y * K y ^ (1 / p)) (g := fun y ↦ K y ^ (1 / q))
    (hf.mul (hK.pow_const (1 / p))) (hK.pow_const (1 / q))
  have e1 : ∫⁻ y, (f y * K y ^ (1 / p)) ^ p ∂μ = ∫⁻ y, f y ^ p * K y ∂μ :=
    lintegral_congr fun y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
  have e2 : ∫⁻ y, (K y ^ (1 / q)) ^ q ∂μ = ∫⁻ y, K y ∂μ :=
    lintegral_congr fun y ↦ by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [e1, e2] at h
  exact e0.trans_le h

/-- **Jensen's inequality for `t ↦ tᵖ`** against a density `K` with `∫⁻ K dμ = 1`: for conjugate
exponents `p, q`, `(∫⁻ f K dμ)ᵖ ≤ ∫⁻ fᵖ K dμ`. -/
theorem lintegral_mul_rpow_le_of_lintegral_eq_one {μ : Measure α} {p q : ℝ}
    (hpq : p.HolderConjugate q) {f K : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hK : AEMeasurable K μ)
    (hK1 : ∫⁻ y, K y ∂μ = 1) :
    (∫⁻ y, f y * K y ∂μ) ^ p ≤ ∫⁻ y, f y ^ p * K y ∂μ := by
  have h := lintegral_mul_le_Lp_mul_Lq_weight μ hpq hf hK
  rw [hK1, ENNReal.one_rpow, mul_one] at h
  calc (∫⁻ y, f y * K y ∂μ) ^ p ≤ ((∫⁻ y, f y ^ p * K y ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hpq.pos.le
    _ = ∫⁻ y, f y ^ p * K y ∂μ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one]

end ENNReal

namespace MeasureTheory

/-- The extended norm of `∫ v k dμ` for a nonnegative real `k` is at most `∫⁻ ‖v‖ₑ k dμ`. -/
theorem enorm_integral_mul_le_lintegral_enorm_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v k : α → ℝ} (hk : ∀ y, 0 ≤ k y) :
    ‖∫ y, v y * k y ∂μ‖ₑ ≤ ∫⁻ y, ‖v y‖ₑ * ENNReal.ofReal (k y) ∂μ :=
  (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y ↦ by
    rw [enorm_mul, Real.enorm_of_nonneg (hk y)])

/-- **Hölder's inequality against a probability density**, raised to the power `p`: if `k ≥ 0` and
`∫ k dμ = 1`, then `‖∫ v k dμ‖ᵖ ≤ ∫ ‖v‖ᵖ k dμ`. -/
theorem enorm_integral_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ}
    (hpq : p.HolderConjugate q) {v k : α → ℝ} (hk : ∀ y, 0 ≤ k y)
    (hk1 : ∫⁻ y, ENNReal.ofReal (k y) ∂μ = 1) (hv : AEMeasurable v μ) (hkm : AEMeasurable k μ) :
    ‖∫ y, v y * k y ∂μ‖ₑ ^ p ≤ ∫⁻ y, ‖v y‖ₑ ^ p * ENNReal.ofReal (k y) ∂μ := by
  exact (ENNReal.rpow_le_rpow (enorm_integral_mul_le_lintegral_enorm_mul hk) hpq.pos.le).trans
    (ENNReal.lintegral_mul_rpow_le_of_lintegral_eq_one hpq hv.enorm hkm.ennreal_ofReal hk1)

end MeasureTheory
