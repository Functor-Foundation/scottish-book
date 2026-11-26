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

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Separated multiples of an irrational number

For an irrational `r > 0`, every `ε ∈ (0, 1]` and every `N` there are natural numbers `a`, `n`
with `n ≥ N` and `ε / 2 ≤ |a - n r| ≤ ε`. (Take a Dirichlet approximation `(j, k)` with
`γ = |k r - j|` tiny and multiply it by `⌈ε / (2 γ)⌉`.)

## Main statements

* `Irrational.exists_int_int_abs_mul_sub_pos_le`: Dirichlet approximation with a nonzero error.
* `Irrational.exists_nat_nat_abs_mul_sub_pos_le`: the same with natural `j`, `k` for `r > 0`
  and `δ ≤ 1`.
* `exists_nat_div_le_and_half_le_mul_le`: a multiple of a small `γ > 0` in `[ε / 2, ε]`.
* `abs_natCast_mul_sub_natCast_mul_mul`: `|J j - (J k) r| = J |k r - j|`.
* `Irrational.exists_nat_half_le_abs_sub_mul_le`.
-/

@[expose] public section

/-- Dirichlet approximation of an irrational number with a nonzero error: for every `δ > 0`
there are integers `j`, `k > 0` with `0 < |k r - j| ≤ δ`. -/
theorem Irrational.exists_int_int_abs_mul_sub_pos_le {r : ℝ} (hr : Irrational r) {δ : ℝ}
    (hδ : 0 < δ) : ∃ j k : ℤ, 0 < k ∧ 0 < |(k : ℝ) * r - j| ∧ |(k : ℝ) * r - j| ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le r (Nat.succ_pos n)
  refine ⟨j, k, hk0, abs_pos.2 ((hr.intCast_mul hk0.ne').sub_intCast j).ne_zero, hjk.trans ?_⟩
  rw [div_lt_iff₀ hδ] at hn
  rw [div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- Dirichlet approximation of an irrational `r > 0` by natural numbers: for `δ ∈ (0, 1]` there
are natural numbers `j`, `k > 0` with `0 < |k r - j| ≤ δ`. -/
theorem Irrational.exists_nat_nat_abs_mul_sub_pos_le {r : ℝ} (hr : Irrational r) (hr0 : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ j k : ℕ, 0 < k ∧ 0 < |(k : ℝ) * r - j| ∧ |(k : ℝ) * r - j| ≤ δ := by
  obtain ⟨j, k, hk0, hγpos, hγle⟩ := hr.exists_int_int_abs_mul_sub_pos_le hδ
  have hj0 : 0 ≤ j := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have : (-1 : ℝ) < j := by nlinarith [le_abs_self ((k : ℝ) * r - j)]
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  lift j to ℕ using hj0
  lift k to ℕ using hk0.le
  exact ⟨j, k, by exact_mod_cast hk0, by exact_mod_cast hγpos, by exact_mod_cast hγle⟩

/-- For `0 < γ ≤ ε / 2` some multiple `J γ`, with `J ≥ ε / (2 γ)`, lies in `[ε / 2, ε]`. -/
theorem exists_nat_div_le_and_half_le_mul_le {γ ε : ℝ} (hγ : 0 < γ) (hγε : γ ≤ ε / 2) :
    ∃ J : ℕ, ε / (2 * γ) ≤ J ∧ ε / 2 ≤ J * γ ∧ J * γ ≤ ε := by
  have hε : 0 < ε := by linarith
  have h0 := Nat.le_ceil (ε / (2 * γ))
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ε / (2 * γ) by positivity)
  have h2 : (ε / (2 * γ) + 1) * γ = ε / 2 + γ := by field_simp
  refine ⟨⌈ε / (2 * γ)⌉₊, h0, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at h0
    linarith
  · linarith [mul_lt_mul_of_pos_right h1 hγ]

/-- Scaling an approximation by a natural factor: `|J j - (J k) r| = J |k r - j|`. -/
theorem abs_natCast_mul_sub_natCast_mul_mul (r : ℝ) (J j k : ℕ) :
    |((J * j : ℕ) : ℝ) - ((J * k : ℕ) : ℝ) * r| = J * |(k : ℝ) * r - j| := by
  rw [show ((J * j : ℕ) : ℝ) - ((J * k : ℕ) : ℝ) * r = -((J : ℝ) * ((k : ℝ) * r - j)) by
    push_cast; ring, abs_neg, abs_mul, Nat.abs_cast]

/-- For an irrational `r > 0`, `ε ∈ (0, 1]` and `N`, some multiple `n r` with `n ≥ N` lies at
distance between `ε / 2` and `ε` from a natural number. -/
theorem Irrational.exists_nat_half_le_abs_sub_mul_le {r : ℝ} (hr : Irrational r) (hr0 : 0 < r)
    {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (N : ℕ) :
    ∃ a n : ℕ, N ≤ n ∧ ε / 2 ≤ |(a : ℝ) - n * r| ∧ |(a : ℝ) - n * r| ≤ ε := by
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨j, k, hk0, hγpos, hγle⟩ := hr.exists_nat_nat_abs_mul_sub_pos_le hr0
    (show 0 < ε / (2 * (N + 1)) by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hγhalf : |(k : ℝ) * r - j| ≤ ε / 2 :=
    hγle.trans (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
  obtain ⟨J, hJge, hJ1, hJ2⟩ := exists_nat_div_le_and_half_le_mul_le hγpos hγhalf
  have hJN : (N : ℝ) + 1 ≤ J := by
    refine le_trans ?_ hJge
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hγle
    nlinarith
  refine ⟨J * j, J * k, ?_, ?_⟩
  · have : N + 1 ≤ J := by exact_mod_cast hJN
    nlinarith
  · rw [abs_natCast_mul_sub_natCast_mul_mul]
    exact ⟨hJ1, hJ2⟩
