/-
Copyright 2026 Functor Foundation.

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
import Funktor.P5.Statistical

/-!
# Scottish Book Problem 5: a matrix method for bounded sequences

Rows are indexed by pairs `(b, E)` with `E ⊆ {0, …, b - 1}`; row `i ∈ [2 ^ b, 2 ^ (b + 1))` has
level `b = ⌊log₂ i⌋` and its own subset `E`, and on a sequence `x` it gives

  `avg_b x + (1/b) ∑_{k ∈ E} (x k - avg_b x)`,   where `avg_b x = (1/b) ∑_{k<b} x k`.

(rows `0` and `1`, of level `0`, are zero). The weights `(1 + [k ∈ E]) / b - |E| / b ^ 2` are
nonnegative and sum to `1`, and each column tends to `0`, so the method is regular (permanent);
this is not needed below. With `y = x - L` the row minus `L` is
`(1 - |E|/b) avg_b y + (1/b) ∑_{k ∈ E} y k`. Its absolute value is at most
`2 (1/b) ∑_{k<b} |y k|`, and if all rows of level `b` are within `δ` of `L`, the rows with
`E = ∅`, `E = {y > 0}`, `E = {y < 0}` give `(1/b) ∑_{k<b} |y k| < 4 δ`. So the method sums `x` to
`L` exactly when the mean
deviation `cesaroDev x L` tends to `0`, which for bounded `x` is asymptotic convergence
(`Funktor.P5.Statistical`).
-/

open ScottishBook5 Filter Topology Finset

namespace Funktor.SB5

/-- The level `⌊log₂ i⌋` of row `i`. -/
def rowLevel (i : ℕ) : ℕ := Nat.log 2 i

/-- The subset of `{0, …, rowLevel i - 1}` attached to row `i`. -/
noncomputable def rowSet (i : ℕ) : Finset ℕ :=
  ((range (rowLevel i)).powerset.toList).getD (i - 2 ^ rowLevel i) ∅

lemma rowSet_subset (i : ℕ) : rowSet i ⊆ range (rowLevel i) := by
  unfold rowSet
  by_cases h : i - 2 ^ rowLevel i < ((range (rowLevel i)).powerset.toList).length
  · rw [List.getD_eq_getElem _ _ h]
    have hE := List.getElem_mem h
    rw [mem_toList, mem_powerset] at hE
    exact hE
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact empty_subset _

/-- Every subset of `{0, …, b - 1}` is attached to some row of level `b`, beyond `2 ^ b`. -/
lemma exists_row (b : ℕ) (E : Finset ℕ) (hE : E ⊆ range b) :
    ∃ i, 2 ^ b ≤ i ∧ rowLevel i = b ∧ rowSet i = E := by
  have hmem : E ∈ (range b).powerset.toList := by simpa using hE
  obtain ⟨m, hm, hmE⟩ := List.mem_iff_getElem.1 hmem
  have hlen : ((range b).powerset.toList).length = 2 ^ b := by simp
  have hm' : m < 2 ^ b := hlen ▸ hm
  have hlev : rowLevel (2 ^ b + m) = b := by
    unfold rowLevel
    rw [Nat.log_eq_iff (Or.inr ⟨one_lt_two, by positivity⟩)]
    constructor
    · omega
    · rw [pow_succ]; omega
  refine ⟨2 ^ b + m, by omega, hlev, ?_⟩
  unfold rowSet
  rw [hlev, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hm, hmE]

lemma tendsto_rowLevel : Tendsto rowLevel atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  exact ⟨2 ^ B, fun i hi ↦ Nat.le_log_of_pow_le one_lt_two hi⟩

/-- The matrix. -/
noncomputable def mat (i k : ℕ) : ℝ :=
  if k < rowLevel i then
    ((1 : ℝ) + if k ∈ rowSet i then 1 else 0) / rowLevel i -
      (#(rowSet i) : ℝ) / (rowLevel i : ℝ) ^ 2
  else 0

lemma mat_eq_zero {i k : ℕ} (hk : rowLevel i ≤ k) : mat i k = 0 := by
  simp [mat, not_lt.2 hk]

lemma summable_mat (x : ℕ → ℝ) (i : ℕ) : Summable fun k ↦ mat i k * x k :=
  summable_of_ne_finset_zero (s := range (rowLevel i)) fun k hk ↦ by
    rw [mat_eq_zero (by simpa using hk), zero_mul]

lemma tsum_mat (x : ℕ → ℝ) (i : ℕ) :
    ∑' k, mat i k * x k = ∑ k ∈ range (rowLevel i), mat i k * x k :=
  tsum_eq_sum fun k hk ↦ by rw [mat_eq_zero (by simpa using hk), zero_mul]

/-- The row minus `L`, in terms of `y = x - L`. -/
lemma row_sub (x : ℕ → ℝ) (L : ℝ) {i : ℕ} (hi : 0 < rowLevel i) :
    ∑' k, mat i k * x k - L =
      (1 - (#(rowSet i) : ℝ) / rowLevel i) * ((∑ k ∈ range (rowLevel i), (x k - L)) / rowLevel i) +
        (∑ k ∈ rowSet i, (x k - L)) / rowLevel i := by
  set b := rowLevel i with hb
  set E := rowSet i with hE
  have hEs : E ⊆ range b := rowSet_subset i
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [tsum_mat]
  have h1 : ∑ k ∈ range b, mat i k * x k =
      (∑ k ∈ range b, x k) / b + (∑ k ∈ E, x k) / b - #E / (b : ℝ) ^ 2 * ∑ k ∈ range b, x k := by
    have : ∀ k ∈ range b, mat i k * x k =
        x k / b + (if k ∈ E then x k else 0) / b - #E / (b : ℝ) ^ 2 * x k := by
      intro k hk
      rw [mem_range] at hk
      simp only [mat, ← hb, ← hE, if_pos hk]
      split_ifs <;> ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum,
      ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hEs]
  rw [h1, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul]
  field_simp
  ring

lemma abs_row_sub_le (x : ℕ → ℝ) (L : ℝ) {i : ℕ} (hi : 0 < rowLevel i) :
    |∑' k, mat i k * x k - L| ≤ 2 * cesaroDev x L (rowLevel i) := by
  set b := rowLevel i with hb
  set E := rowSet i with hE
  have hEs : E ⊆ range b := rowSet_subset i
  have hb0 : (0 : ℝ) < b := by positivity
  have hEb : (#E : ℝ) ≤ b := by exact_mod_cast (card_le_card hEs).trans (card_range b).le
  set D := ∑ k ∈ range b, |x k - L| with hD
  have hT : |∑ k ∈ range b, (x k - L)| ≤ D := abs_sum_le_sum_abs _ _
  have hU : |∑ k ∈ E, (x k - L)| ≤ D :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg hEs fun _ _ _ ↦ abs_nonneg _)
  have hc : 0 ≤ 1 - (#E : ℝ) / b := by rw [sub_nonneg, div_le_one hb0]; exact hEb
  have hc1 : 1 - (#E : ℝ) / b ≤ 1 := by
    have : 0 ≤ (#E : ℝ) / b := by positivity
    linarith
  rw [row_sub x L hi, ← hb, ← hE]
  unfold cesaroDev
  rw [← hD]
  calc _ ≤ |(1 - (#E : ℝ) / b) * ((∑ k ∈ range b, (x k - L)) / b)| +
        |(∑ k ∈ E, (x k - L)) / b| := abs_add_le _ _
    _ ≤ 1 * (D / b) + D / b := by
        rw [abs_mul, abs_div, abs_div, abs_of_pos hb0, abs_of_nonneg hc]
        gcongr
    _ = 2 * (D / b) := by ring

/-- Rows of the method converge to `L` once the mean deviation tends to `0`. -/
lemma rows_of_cesaroDev {x : ℕ → ℝ} {L : ℝ} (h : Tendsto (cesaroDev x L) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ∑' k, mat i k * x k) atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun i ↦ 2 * cesaroDev x L (rowLevel i)) atTop (𝓝 0) := by
    simpa using (h.comp tendsto_rowLevel).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h3
  filter_upwards [tendsto_rowLevel.eventually_gt_atTop 0] with i hi
  exact abs_row_sub_le x L hi

/-- Conversely, rows converging to `L` force the mean deviation to tend to `0`. -/
lemma cesaroDev_of_rows {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun i ↦ ∑' k, mat i k * x k) atTop (𝓝 L)) :
    Tendsto (cesaroDev x L) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 6) (by positivity)
  refine ⟨N + 1, fun b hb ↦ ?_⟩
  have hb1 : 0 < b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  set y : ℕ → ℝ := fun k ↦ x k - L with hy
  -- every row of level `b` is within `ε / 6` of `L`
  have hrow : ∀ E ⊆ range b,
      |(1 - (#E : ℝ) / b) * ((∑ k ∈ range b, y k) / b) + (∑ k ∈ E, y k) / b| < ε / 6 := by
    intro E hE
    obtain ⟨i, hi, hlev, hsub⟩ := exists_row b E hE
    have hiN : N ≤ i := by
      have : b < 2 ^ b := Nat.lt_two_pow_self
      omega
    have := hN i hiN
    rw [Real.dist_eq, row_sub x L (by omega), hlev, hsub] at this
    exact this
  have hT : |(∑ k ∈ range b, y k) / b| < ε / 6 := by simpa using hrow ∅ (empty_subset _)
  -- the sum over `E` alone is within `ε / 3`
  have hU : ∀ E ⊆ range b, |(∑ k ∈ E, y k) / b| < ε / 3 := by
    intro E hE
    have hEb : (#E : ℝ) ≤ b := by exact_mod_cast (card_le_card hE).trans (card_range b).le
    have hc : |1 - (#E : ℝ) / b| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : (#E : ℝ) / b ≤ 1 := by rw [div_le_one hb0]; exact hEb
        linarith
      · have : 0 ≤ (#E : ℝ) / b := by positivity
        linarith
    have h1 := hrow E hE
    have h2 : |(1 - (#E : ℝ) / b) * ((∑ k ∈ range b, y k) / b)| < ε / 6 := by
      rw [abs_mul]
      calc _ ≤ 1 * |(∑ k ∈ range b, y k) / b| := by gcongr
        _ < ε / 6 := by rw [one_mul]; exact hT
    have h3 := abs_sub ((1 - (#E : ℝ) / b) * ((∑ k ∈ range b, y k) / b) + (∑ k ∈ E, y k) / b)
      ((1 - (#E : ℝ) / b) * ((∑ k ∈ range b, y k) / b))
    rw [add_sub_cancel_left] at h3
    linarith
  -- the positive and negative parts
  have hsplit : ∑ k ∈ range b, |y k| =
      ∑ k ∈ range b with 0 < y k, y k - ∑ k ∈ range b with y k < 0, y k := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (y k) 0 with hk | hk | hk
    · simp [hk, not_lt.2 hk.le, abs_of_neg hk]
    · simp [hk]
    · simp [hk, not_lt.2 hk.le, abs_of_pos hk]
  have hP := hU _ (filter_subset (fun k ↦ 0 < y k) (range b))
  have hQ := hU _ (filter_subset (fun k ↦ y k < 0) (range b))
  have hnn : 0 ≤ cesaroDev x L b := by unfold cesaroDev; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  unfold cesaroDev
  change (∑ k ∈ range b, |y k|) / b < ε
  rw [hsplit, sub_div]
  have hP' := (abs_lt.1 hP).2
  have hQ' := (abs_lt.1 hQ).1
  linarith

/-- On bounded sequences, the method `mat` sums `x` to `L` exactly when `x` is asymptotically
convergent to `L`. -/
theorem matrixSums_mat_iff {x : ℕ → ℝ} (hx : BddAbove (Set.range fun n ↦ |x n|)) (L : ℝ) :
    MatrixSums mat x L ↔ AsymptoticallyConverges x L := by
  obtain ⟨M, hM⟩ := hx
  have hC : ∀ k, |x k - L| ≤ M + |L| := fun k ↦
    (abs_sub _ _).trans (by have := hM ⟨k, rfl⟩; simp only at this; linarith)
  constructor
  · rintro ⟨-, h⟩
    exact asymp_of_cesaroDev (cesaroDev_of_rows h)
  · intro h
    exact ⟨summable_mat x, rows_of_cesaroDev (cesaroDev_of_asymp hC h)⟩

end Funktor.SB5
