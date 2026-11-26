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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Averages along residue classes

* `Finset.sum_range_mul_eq_sum_sum`: a sum over `n < q M` splits into the residue classes mod `q`.
* `abs_average_sub_average_le`, `tendsto_average_of_tendsto_average_mul`: for a sequence with
  values in `[0, 1]`, averages close in length are close, so convergence of the averages along the
  multiples of `q` gives convergence of all averages.
* `tendsto_average_of_residues`: for a sequence with values in `[0, 1]`, if the averages along
  every residue class mod `q` converge, then the averages of the whole sequence converge to the
  mean of the limits.

Used for Problem 152 of the Scottish Book.
-/

@[expose] public section

open Filter Topology

theorem Finset.sum_range_mul_eq_sum_sum {β : Type*} [AddCommMonoid β] (f : ℕ → β) (q M : ℕ) :
    ∑ n ∈ Finset.range (q * M), f n =
      ∑ r ∈ Finset.range q, ∑ m ∈ Finset.range M, f (q * m + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]

/-- Partial sums of a sequence with values in `[0, 1]` grow by at least `0` and at most `N - K`
from `K` to `N`. -/
theorem sum_range_sub_sum_range_mem_Icc {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    {K N : ℕ} (hKN : K ≤ N) :
    0 ≤ ∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range K, a n ∧
      ∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range K, a n ≤ (N : ℝ) - K := by
  rw [← Finset.sum_range_add_sum_Ico a hKN, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun n _ ↦ ha0 n, ?_⟩
  calc ∑ n ∈ Finset.Ico K N, a n ≤ ∑ n ∈ Finset.Ico K N, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ ha1 n
    _ = (N : ℝ) - K := by simp [Nat.cast_sub hKN]

/-- The averages over `[0, N)` and `[0, K)` of a sequence with values in `[0, 1]` differ by at most
`2 q / N` when `0 < K ≤ N ≤ K + q`. -/
theorem abs_average_sub_average_le {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    {q K N : ℕ} (hK : 0 < K) (hKN : K ≤ N) (hNK : N ≤ K + q) :
    |(∑ n ∈ Finset.range N, a n) / N - (∑ n ∈ Finset.range K, a n) / K| ≤ 2 * q / N := by
  set S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, a n
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (hK.trans_le hKN)
  have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
  have hNK' : (N : ℝ) - K ≤ q := by
    have : (N : ℝ) ≤ K + q := by exact_mod_cast hNK
    linarith
  obtain ⟨d1, d2⟩ := sum_range_sub_sum_range_mem_Icc ha0 ha1 hKN
  obtain ⟨e1, e2⟩ := sum_range_sub_sum_range_mem_Icc ha0 ha1 (Nat.zero_le K)
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero] at e1 e2
  have hnum : |S N * K - N * S K| ≤ 2 * q * K := by
    have f1 : (S N - S K) * K ≤ q * K := mul_le_mul_of_nonneg_right (d2.trans hNK') hK0.le
    have f2 : 0 ≤ (S N - S K) * K := mul_nonneg d1 hK0.le
    have f3 : S K * (N - K) ≤ K * q := mul_le_mul e2 hNK' (by linarith) hK0.le
    have f4 : 0 ≤ S K * (N - K) := mul_nonneg e1 (by linarith)
    rw [abs_le]; constructor <;> nlinarith
  calc |S N / N - S K / K| = |S N * K - N * S K| / (N * K) := by
        rw [div_sub_div _ _ hN0.ne' hK0.ne', abs_div, abs_of_pos (mul_pos hN0 hK0)]
    _ ≤ 2 * q * K / (N * K) := by gcongr
    _ = 2 * q / N := by field_simp

/-- If the averages of a sequence with values in `[0, 1]` converge along the multiples of `q`,
they converge. -/
theorem tendsto_average_of_tendsto_average_mul {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : ∀ n, a n ≤ 1) {q : ℕ} (hq : 0 < q) {ℓ : ℝ}
    (h : Tendsto (fun M : ℕ ↦ (∑ n ∈ Finset.range (q * M), a n) / (q * M : ℕ)) atTop (𝓝 ℓ)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / N) atTop (𝓝 ℓ) := by
  have herr : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / N -
      (∑ n ∈ Finset.range (q * (N / q)), a n) / (q * (N / q) : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 * (q : ℝ)))
    filter_upwards [eventually_ge_atTop q] with N hN
    rw [Real.norm_eq_abs]
    refine abs_average_sub_average_le ha0 ha1 (Nat.mul_pos hq (Nat.div_pos hN hq))
      (Nat.mul_div_le N q) ?_
    have := Nat.lt_div_mul_add (a := N) hq
    rw [mul_comm]
    omega
  have := (h.comp (Nat.tendsto_div_const_atTop hq.ne')).add herr
  rw [add_zero] at this
  refine this.congr fun N ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- If `a` takes values in `[0, 1]` and its averages along every residue class `r` mod `q` converge
to `L r`, then the averages of `a` converge to the mean `(∑ r < q, L r) / q`. -/
theorem tendsto_average_of_residues (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1) {q : ℕ}
    (hq : 0 < q) (L : ℕ → ℝ)
    (h : ∀ r < q, Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, a (q * m + r)) / M) atTop
      (𝓝 (L r))) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, a n) / N) atTop
      (𝓝 ((∑ r ∈ Finset.range q, L r) / q)) := by
  refine tendsto_average_of_tendsto_average_mul ha0 ha1 hq ?_
  refine ((tendsto_finsetSum (Finset.range q) fun r hr ↦
    h r (Finset.mem_range.1 hr)).div_const (q : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  simp only [Finset.sum_range_mul_eq_sum_sum, ← Finset.sum_div, div_div, Nat.cast_mul]
  rw [mul_comm]
