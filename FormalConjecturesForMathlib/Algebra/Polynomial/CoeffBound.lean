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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coefficient bounds for polynomials bounded on the rationals of `[0, 1]`

If `|∑_{i < m} aᵢ t^(i+1)| ≤ B` for all rational `t ∈ [0, 1]`, then `|aᵢ| ≤ K * B` for all
`i < m`, with a constant `K` depending only on `m`. The proof is by induction on `m`: the
polynomial `2^(m+1) q(t/2) - q(t)` has one coefficient fewer, and the top coefficient is read
off at `t = 1`.

## Main definitions

* `Real.reducedCoeff m a i`: the coefficients `(2^(m+1) - 2^(i+1)) aᵢ / 2^(i+1)` of
  `2^(m+1) q(t/2) - q(t)`, where `q(t) = ∑_{i ≤ m} aᵢ t^(i+1)`; the top one vanishes.

## Main statements

* `Real.sum_reducedCoeff_mul_pow`: the identity
  `∑_{i < m} a'ᵢ t^(i+1) = 2^(m+1) q(t/2) - q(t)` for every real `t`.
* `Real.abs_le_abs_reducedCoeff`: `|aᵢ| ≤ |a'ᵢ|` for `i < m`.
* `Real.abs_le_add_mul_of_abs_sum_le`: the last term of a sum is bounded by the sum and the
  other terms.
* `Real.exists_abs_coeff_le_of_abs_sum_le`: the coefficient bound.
-/

@[expose] public section

open Finset

namespace Real

/-- The coefficients of `2^(m+1) q(t/2) - q(t)`, where `q(t) = ∑_{i ≤ m} aᵢ t^(i+1)`. -/
noncomputable def reducedCoeff (m : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2 ^ (m + 1) - 2 ^ (i + 1)) * a i / 2 ^ (i + 1)

@[simp]
theorem reducedCoeff_self (m : ℕ) (a : ℕ → ℝ) : reducedCoeff m a m = 0 := by
  simp [reducedCoeff]

/-- Halving the variable and rescaling by `2^(m+1)` kills the top coefficient. -/
theorem sum_reducedCoeff_mul_pow (m : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ range m, reducedCoeff m a i * t ^ (i + 1) =
      2 ^ (m + 1) * ∑ i ∈ range (m + 1), a i * (t / 2) ^ (i + 1) -
        ∑ i ∈ range (m + 1), a i * t ^ (i + 1) := by
  rw [← add_zero (∑ i ∈ range m, _), ← zero_mul (t ^ (m + 1)), ← reducedCoeff_self m a,
    ← sum_range_succ, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [reducedCoeff, div_pow]
  field_simp

/-- If `q` is bounded by `B` on the rationals of `[0, 1]`, then the reduced polynomial is bounded
by `(2^(m+1) + 1) * B` there. -/
theorem abs_sum_reducedCoeff_mul_pow_le {m : ℕ} {a : ℕ → ℝ} {B : ℝ}
    (hB : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → |∑ i ∈ range (m + 1), a i * (t : ℝ) ^ (i + 1)| ≤ B)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |∑ i ∈ range m, reducedCoeff m a i * (t : ℝ) ^ (i + 1)| ≤ (2 ^ (m + 1) + 1) * B := by
  have h1 := hB (t / 2) (by positivity) (by linarith)
  push_cast at h1
  rw [sum_reducedCoeff_mul_pow]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m + 1))]
  nlinarith [hB t ht0 ht1, mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1))]

/-- Below the top index the reduced coefficients dominate the original ones. -/
theorem abs_le_abs_reducedCoeff {m i : ℕ} (a : ℕ → ℝ) (hi : i < m) :
    |a i| ≤ |reducedCoeff m a i| := by
  have hpow : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (m + 1) - 2 ^ (i + 1) := by
    have : (2 : ℝ) ^ (i + 2) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at this
    linarith
  have hpos : (0 : ℝ) < 2 ^ (i + 1) := by positivity
  rw [reducedCoeff, abs_div, abs_mul, abs_of_pos hpos, abs_of_pos (hpos.trans_le hpow),
    le_div_iff₀ hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

/-- The last term of a sum is bounded by the sum and by the bounds on the other terms. -/
theorem abs_le_add_mul_of_abs_sum_le {a : ℕ → ℝ} {n : ℕ} {B C : ℝ}
    (hsum : |∑ k ∈ range (n + 1), a k| ≤ B) (hlow : ∀ k < n, |a k| ≤ C) :
    |a n| ≤ B + n * C := by
  have h2 : |∑ k ∈ range n, a k| ≤ n * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum fun k hk ↦ hlow k (mem_range.mp hk)
  rw [sum_range_succ] at hsum
  have h3 := abs_sub_abs_le_abs_sub (a n) (-(∑ k ∈ range n, a k))
  rw [sub_neg_eq_add, abs_neg, add_comm] at h3
  linarith

/-- A polynomial without constant term which is bounded by `B` on the rationals of `[0, 1]` has
coefficients bounded by `K * B`, with `K` depending only on the number of coefficients. -/
theorem exists_abs_coeff_le_of_abs_sum_le : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℕ → ℝ) (B : ℝ),
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 → |∑ i ∈ range m, a i * (t : ℝ) ^ (i + 1)| ≤ B) →
    ∀ i < m, |a i| ≤ K * B := by
  intro m
  induction m with
  | zero => exact ⟨0, le_rfl, fun a B _ i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    set L := K * (2 ^ (m + 1) + 1) with hL
    refine ⟨1 + (m + 1) * L, by positivity, fun a B hB ↦ ?_⟩
    have hB0 : 0 ≤ B := by simpa using hB 0 le_rfl zero_le_one
    have hlow : ∀ i < m, |a i| ≤ L * B := fun i hi ↦ by
      have := hK _ _ (fun t ↦ abs_sum_reducedCoeff_mul_pow_le hB) i hi
      linarith [abs_le_abs_reducedCoeff a hi]
    have htop := abs_le_add_mul_of_abs_sum_le (by simpa using hB 1 zero_le_one le_rfl) hlow
    intro i hi
    have hLB : 0 ≤ L * B := mul_nonneg (by positivity) hB0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · nlinarith [hlow i hi', mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hLB]
    · nlinarith

end Real
