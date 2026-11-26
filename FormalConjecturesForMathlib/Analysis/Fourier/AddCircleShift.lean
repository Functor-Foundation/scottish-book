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

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier coefficients of translates

* `fourier_add_apply`: `fourier n (x + y) = fourier n x * fourier n y`.
* `fourierCoeff_comp_add_right`: translating a function on `AddCircle T` by `a` multiplies its
  `k`-th Fourier coefficient by `fourier k a`.

Used for Problem 141 of the Scottish Book (rotations of the circle).
-/

@[expose] public section

open MeasureTheory AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
/-- `fourier n (x + y) = fourier n x * fourier n y`. -/
theorem fourier_add_apply (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

/-- Translating a function multiplies its Fourier coefficients by a character. -/
theorem fourierCoeff_comp_add_right (f : AddCircle T → ℂ) (a : AddCircle T) (k : ℤ) :
    fourierCoeff (fun x ↦ f (x + a)) k = fourier k a * fourierCoeff f k := by
  rw [fourierCoeff.eq_1, fourierCoeff.eq_1]
  have h := integral_add_right_eq_self (μ := haarAddCircle)
    (fun x ↦ fourier (-k) (x - a) • f x) a
  simp only [add_sub_cancel_right] at h
  rw [h, ← smul_eq_mul, ← integral_smul]
  congr 1
  funext y
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_eq_add_neg, fourier_add_apply]
  have : fourier (-k) (-a) = fourier k a := by
    simp only [fourier_apply, smul_neg, neg_smul, neg_neg]
  rw [this]
  ring

