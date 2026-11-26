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

public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The integral of the Jacobian is the measure of the image

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 4). Intended location:
`Mathlib/MeasureTheory/Function/Jacobian.lean`, after `integral_image_eq_integral_abs_det_fderiv_smul`.

Mathlib has the `lintegral` form `lintegral_abs_det_fderiv_eq_addHaar_image`; this is the Bochner
integral form, convenient when the determinant is used as a real-valued function (as in the
analytic proof of Brouwer's fixed point theorem, where `∫_{ball} det (1 + t Dg) = vol (ball)`).
-/

@[expose] public section

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}

/-- If `f` is injective and differentiable on a measurable set `s`, the integral of
`|det f'|` over `s` is the measure of `f '' s` (as a real number). -/
theorem integral_abs_det_fderiv_eq_addHaar_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    ∫ x in s, |(f' x).det| ∂μ = μ.real (f '' s) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ hs hf' hf (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, setIntegral_const] at h
  exact h.symm

/-- Variant with a nonnegative determinant: no absolute value. -/
theorem integral_det_fderiv_eq_addHaar_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s)
    (hpos : ∀ x ∈ s, 0 ≤ (f' x).det) :
    ∫ x in s, (f' x).det ∂μ = μ.real (f '' s) := by
  rw [← integral_abs_det_fderiv_eq_addHaar_image μ hs hf' hf]
  exact setIntegral_congr_fun hs fun x hx ↦ (abs_of_nonneg (hpos x hx)).symm
