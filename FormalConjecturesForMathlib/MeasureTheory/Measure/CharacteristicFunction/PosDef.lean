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

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Positive definiteness of the characteristic function

For a finite measure `μ` on a real inner product space, the characteristic function `charFun μ`
is positive definite (Bochner's easy direction): for points `xₖ` and complex weights `cₖ`,

  `∑ₖ ∑ₗ cₖ c̄ₗ charFun μ (xₖ - xₗ) = ∫ ‖∑ₖ cₖ exp (i ⟪v, xₖ⟫)‖² dμ(v)`,

so the left-hand side is real and nonnegative.

## Main results

* `MeasureTheory.sum_sum_mul_conj_charFun`: the identity above.
* `MeasureTheory.re_sum_sum_mul_conj_charFun_nonneg`, `MeasureTheory.im_sum_sum_mul_conj_charFun`:
  the quadratic form is real and nonnegative.
-/

@[expose] public section

open MeasureTheory Complex ComplexConjugate
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {mE : MeasurableSpace E}
  [OpensMeasurableSpace E] {μ : Measure E} {ι : Type*}

/-- The characteristic function is positive definite: the quadratic form
`∑ₖ ∑ₗ cₖ c̄ₗ φ(xₖ - xₗ)` is the integral of `‖∑ₖ cₖ exp (i ⟪v, xₖ⟫)‖²`. -/
theorem sum_sum_mul_conj_charFun [IsFiniteMeasure μ] (s : Finset ι) (c : ι → ℂ) (x : ι → E) :
    ∑ k ∈ s, ∑ l ∈ s, c k * conj (c l) * charFun μ (x k - x l) =
      ((∫ v, ‖∑ k ∈ s, c k * exp (⟪v, x k⟫ * I)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hint : ∀ t : E, Integrable (fun v ↦ exp (⟪v, t⟫ * I)) μ := fun t ↦
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp)
  have hpt : ∀ v : E, ∑ k ∈ s, ∑ l ∈ s, c k * conj (c l) * exp (⟪v, x k - x l⟫ * I) =
      ((‖∑ k ∈ s, c k * exp (⟪v, x k⟫ * I)‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    push_cast
    rw [← mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, inner_sub_right, ofReal_sub, sub_mul,
      exp_sub, div_eq_mul_inv, ← exp_neg]
    ring_nf
  rw [← integral_complex_ofReal]
  simp_rw [← hpt, charFun_apply]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hint _).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (hint _).const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul]

theorem re_sum_sum_mul_conj_charFun_nonneg [IsFiniteMeasure μ] (s : Finset ι) (c : ι → ℂ)
    (x : ι → E) : 0 ≤ (∑ k ∈ s, ∑ l ∈ s, c k * conj (c l) * charFun μ (x k - x l)).re := by
  rw [sum_sum_mul_conj_charFun, ofReal_re]
  exact integral_nonneg fun _ ↦ by positivity

theorem im_sum_sum_mul_conj_charFun [IsFiniteMeasure μ] (s : Finset ι) (c : ι → ℂ) (x : ι → E) :
    (∑ k ∈ s, ∑ l ∈ s, c k * conj (c l) * charFun μ (x k - x l)).im = 0 := by
  rw [sum_sum_mul_conj_charFun, ofReal_im]

end MeasureTheory
