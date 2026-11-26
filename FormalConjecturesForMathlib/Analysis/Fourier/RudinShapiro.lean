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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Rudin–Shapiro polynomials

The Rudin–Shapiro pair (after H. S. Shapiro and W. Rudin) `P_r, Q_r` of polynomials of degree
`< 2^r` with coefficients `±1`, defined by `P_0 = Q_0 = 1`, `P_{r+1} = P_r + z^{2^r} Q_r`,
`Q_{r+1} = P_r - z^{2^r} Q_r`. On the unit circle `‖P_r‖² + ‖Q_r‖² = 2^(r+1)`, so these
polynomials are flat: `‖P_r(z)‖ ≤ √(2^(r+1))` although they have `2^r` coefficients of modulus
one.

## Main results

* `RudinShapiro.abs_coeffs`: all coefficients are `±1`.
* `RudinShapiro.norm_polyP_sq_add_norm_polyQ_sq`: `‖P_r(z)‖² + ‖Q_r(z)‖² = 2^(r+1)` for `‖z‖ = 1`.
* `RudinShapiro.norm_polyP_le`: `‖P_r(z)‖ ≤ √(2^(r+1))` for `‖z‖ = 1`.
-/

@[expose] public section

namespace RudinShapiro

open Finset Complex

/-- The Rudin–Shapiro pair: coefficient sequences of `P_r` and `Q_r` (only indices `< 2^r` are
used). `P_{r+1} = P_r + z^{2^r} Q_r`, `Q_{r+1} = P_r - z^{2^r} Q_r`. -/
def coeffs : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | r + 1 => (fun k ↦ if k < 2 ^ r then (coeffs r).1 k else (coeffs r).2 (k - 2 ^ r),
      fun k ↦ if k < 2 ^ r then (coeffs r).1 k else -(coeffs r).2 (k - 2 ^ r))

lemma abs_coeffs (r k : ℕ) : |(coeffs r).1 k| = 1 ∧ |(coeffs r).2 k| = 1 := by
  induction r generalizing k with
  | zero => simp [coeffs]
  | succ r ih =>
    simp only [coeffs]
    split_ifs <;> simp [ih]

/-- The Rudin–Shapiro polynomial `P_r`. -/
noncomputable def polyP (r : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range (2 ^ r), ((coeffs r).1 k : ℂ) * z ^ k

/-- The Rudin–Shapiro polynomial `Q_r`. -/
noncomputable def polyQ (r : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range (2 ^ r), ((coeffs r).2 k : ℂ) * z ^ k

lemma polyP_succ (r : ℕ) (z : ℂ) : polyP (r + 1) z = polyP r z + z ^ (2 ^ r) * polyQ r z := by
  unfold polyP polyQ
  rw [pow_succ, mul_two, sum_range_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun k hk ↦ by simp [coeffs, mem_range.1 hk]
  · exact sum_congr rfl fun k _ ↦ by simp [coeffs, pow_add]; ring

lemma polyQ_succ (r : ℕ) (z : ℂ) : polyQ (r + 1) z = polyP r z - z ^ (2 ^ r) * polyQ r z := by
  unfold polyP polyQ
  rw [pow_succ, mul_two, sum_range_add, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun k hk ↦ by simp [coeffs, mem_range.1 hk]
  · exact sum_congr rfl fun k _ ↦ by simp [coeffs, pow_add]; ring

lemma norm_polyP_sq_add_norm_polyQ_sq (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖polyP r z‖ ^ 2 + ‖polyQ r z‖ ^ 2 = 2 ^ (r + 1) := by
  induction r with
  | zero => simp [polyP, polyQ, coeffs]; norm_num
  | succ r ih =>
    rw [polyP_succ, polyQ_succ, parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hz, one_pow,
      one_mul, ih, pow_succ 2 (r + 1)]
    ring

lemma norm_polyP_le (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖polyP r z‖ ≤ √(2 ^ (r + 1)) := by
  have h := norm_polyP_sq_add_norm_polyQ_sq r hz
  have := Real.abs_le_sqrt (x := ‖polyP r z‖) (y := 2 ^ (r + 1))
    (by nlinarith [sq_nonneg ‖polyQ r z‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at this

end RudinShapiro

end
