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

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Ratios of binomial coefficients

* `Nat.choose_mul_pow_le_choose_mul_pow`: `C(a, k) / C(b, k) ≤ (a / b)^k` for `a ≤ b` (in multiplied
  form), by comparing descending factorials factor by factor.
* `choose_mul_pow_mul_pow_le_one`: one term of the binomial expansion of `(p + q)^N = 1` is at most
  `1`.

Used for Problem 38 of the Scottish Book (random friendships).
-/

@[expose] public section

open Finset

/-- `C(a, k) / C(b, k) ≤ (a / b)^k` for `a ≤ b`, in multiplied form. -/
theorem Nat.choose_mul_pow_le_choose_mul_pow {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a.choose k * b ^ k ≤ b.choose k * a ^ k := by
  have hdesc : ∀ k, a.descFactorial k * b ^ k ≤ b.descFactorial k * a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : (a - k) * b ≤ (b - k) * a := by
        rw [Nat.sub_mul, Nat.sub_mul, mul_comm a b]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hab) _
      calc (a - k) * a.descFactorial k * (b ^ k * b)
          = ((a - k) * b) * (a.descFactorial k * b ^ k) := by ring
        _ ≤ ((b - k) * a) * (b.descFactorial k * a ^ k) := Nat.mul_le_mul h1 ih
        _ = (b - k) * b.descFactorial k * (a ^ k * a) := by ring
  have h := hdesc k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hpos : 0 < k.factorial := k.factorial_pos
  nlinarith [h]

/-- One term of the binomial expansion of `(p + q)^N = 1` is at most `1`. -/
theorem choose_mul_pow_mul_pow_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {N s : ℕ} (hs : s ≤ N) : (N.choose s : ℝ) * p ^ s * q ^ (N - s) ≤ 1 := by
  have h := add_pow p q N
  rw [hpq, one_pow] at h
  rw [h]
  have := Finset.single_le_sum (s := range (N + 1))
    (f := fun m ↦ p ^ m * q ^ (N - m) * (N.choose m : ℝ))
    (fun m _ ↦ by positivity) (mem_range.2 (Nat.lt_succ_of_le hs))
  linarith

