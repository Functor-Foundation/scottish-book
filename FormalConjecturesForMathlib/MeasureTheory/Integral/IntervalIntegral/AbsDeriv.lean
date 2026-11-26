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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Increments bounded by the integral of `|f'|`

* `AbsolutelyContinuousOnInterval.abs_sub_le_integral_abs_deriv`: for `f` absolutely continuous on
  `[a, b]`, `|f b - f a| ≤ ∫ x in a..b, |f' x|`.
* `LipschitzWith.sum_abs_sub_le_integral_abs_deriv`: for Lipschitz `f` and a monotone sequence
  `x`, the variation of `f` along `x 0 ≤ ⋯ ≤ x n` is at most `∫ t in x 0..x n, |f' t|`.
-/

@[expose] public section

open Set MeasureTheory NNReal

theorem AbsolutelyContinuousOnInterval.abs_sub_le_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b) :
    |f b - f a| ≤ ∫ x in a..b, |deriv f x| := by
  rw [← hf.integral_deriv_eq_sub]
  exact intervalIntegral.abs_integral_le_integral_abs hab

namespace LipschitzWith

variable {f : ℝ → ℝ} {K : ℝ≥0}

theorem intervalIntegrable_abs_deriv (hf : LipschitzWith K f) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ |deriv f x|) volume a b :=
  ((hf.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval).intervalIntegrable_deriv.abs

theorem abs_sub_le_integral_abs_deriv (hf : LipschitzWith K f) {a b : ℝ} (hab : a ≤ b) :
    |f b - f a| ≤ ∫ x in a..b, |deriv f x| :=
  (hf.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval.abs_sub_le_integral_abs_deriv
    hab

theorem sum_abs_sub_le_integral_abs_deriv (hf : LipschitzWith K f) (n : ℕ) {x : ℕ → ℝ}
    (hx : Monotone x) :
    ∑ j ∈ Finset.range n, |f (x (j + 1)) - f (x j)| ≤ ∫ t in x 0..x n, |deriv f t| := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun k _ ↦ hf.intervalIntegrable_abs_deriv _ _)]
  exact Finset.sum_le_sum fun j _ ↦ hf.abs_sub_le_integral_abs_deriv (hx (Nat.le_succ j))

end LipschitzWith
