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
import Funktor.P28.Gaps

/-!
# Windows of partial sums and dense positive terms

Tools for the case of dense terms bounded away from `0` (§3 of Bagemihl–Erdős):
* `abs_sum_Ico_partialSum_sub_le`: for a `C₁`-summable series with sum `σ`, the sum of the partial
  sums over a window `[m, m + t)` is `t σ` up to `ε (m + t)`, for all large `m`;
* `PosDense x`: far enough, every interval `(N, M)` with `M ≥ (1 + η) N` contains a positive term;
* `posDense_of_not_hasGaps`: if the nonzero terms are bounded away from `0` and there are no long
  gaps of zeros, the positive terms are dense (otherwise the partial sums would drop by at least
  `δ` across a window, which the window estimate forbids).
-/

open Finset Filter Topology

namespace Funktor.P28

/-- Positive terms are dense: for every `η > 0`, far enough, every interval `(N, M)` with
`M ≥ (1 + η) N` contains a positive term. -/
def PosDense (x : ℕ → ℝ) : Prop :=
  ∀ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : ℕ, (1 + η) * (N : ℝ) ≤ M → ∃ k, N < k ∧ k < M ∧ 0 < x k

variable {x : ℕ → ℝ} {σ : ℝ}

/-- **Window estimate.** For a `C₁`-summable series with sum `σ`, the sum of the partial sums over
`[m, m + t)` is `t σ` up to `ε (m + t)`, for all large `m`. -/
theorem abs_sum_Ico_partialSum_sub_le (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : ℕ,
      |∑ M ∈ Ico m (m + t), ∑ n ∈ range (M + 1), x n - t * σ| ≤ ε * (m + t) := by
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
  refine ⟨m₀, fun m hm t ↦ ?_⟩
  have h1 := hm₀ m hm
  have h2 := hm₀ (m + t) (by omega)
  rw [Real.dist_eq] at h1 h2
  rw [sum_Ico_eq_sub _ (by omega), sum_range_partialSum_eq, sum_range_partialSum_eq]
  push_cast
  have e : (m + t : ℝ) * cesaroMean x (m + t) - m * cesaroMean x m - t * σ
      = (m + t) * (cesaroMean x (m + t) - σ) - m * (cesaroMean x m - σ) := by ring
  rw [e]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc |(m + t) * (cesaroMean x (m + t) - σ) - m * (cesaroMean x m - σ)|
      ≤ |(m + t) * (cesaroMean x (m + t) - σ)| + |m * (cesaroMean x m - σ)| := abs_sub _ _
    _ = (m + t) * |cesaroMean x (m + t) - σ| + m * |cesaroMean x m - σ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hm0]
    _ ≤ (m + t) * (ε / 2) + m * (ε / 2) := by gcongr
    _ ≤ ε * (m + t) := by nlinarith

/-- **Dense positive terms.** If the nonzero terms are bounded away from `0` and a `C₁`-summable
series has no long gaps of zeros, its positive terms are dense. -/
theorem posDense_of_not_hasGaps {δ : ℝ} (hδ : 0 < δ) (hx : ∀ n, x n ≠ 0 → δ ≤ |x n|)
    (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) (hg : ¬ HasGaps x) : PosDense x := by
  intro η hη
  set η₁ := min η 1 with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη one_pos
  have hη₁1 : η₁ ≤ 1 := min_le_right _ _
  unfold HasGaps at hg
  push Not at hg
  obtain ⟨N₁, hN₁⟩ := hg (η₁ / 16) (by positivity)
  obtain ⟨m₀, hm₀⟩ := abs_sum_Ico_partialSum_sub_le h (ε := η₁ * δ / 64) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 / η₁)
  refine ⟨max N₁ (max m₀ N₂), fun N hN M hM ↦ ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNm₀ : m₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNr : 16 / η₁ < N := hN₂.trans_le (by exact_mod_cast hNN₂)
  have hηN : 16 < η₁ * N := by
    rw [div_lt_iff₀ hη₁0] at hNr
    linarith
  have hM₁ : (1 + η₁) * (N : ℝ) ≤ M :=
    le_trans (by gcongr; exact min_le_left _ _) hM
  by_contra hcon
  push Not at hcon
  -- the window length
  set t := ⌊η₁ * N / 4⌋₊ with ht
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht1 : (t : ℝ) ≤ η₁ * N / 4 := Nat.floor_le (by positivity)
  have ht2 : η₁ * N / 4 < t + 1 := Nat.lt_floor_add_one _
  have ht3 : η₁ * N / 8 ≤ t := by linarith
  have htN : (t : ℝ) ≤ N := by nlinarith
  have h3t : N + 3 * t + 1 < M := by
    have : (N : ℝ) + 3 * t + 1 < M := by nlinarith
    exact_mod_cast this
  -- a nonzero, hence negative, term in `(N + t, N + 2 t]`
  obtain ⟨k₀, hk₀1, hk₀2, hk₀⟩ := hN₁ (N + t) (by omega) (N + 2 * t + 1) (by
    push_cast
    nlinarith)
  have hk₀neg : x k₀ ≤ -δ := by
    have hle : x k₀ ≤ 0 := hcon k₀ (by omega) (by omega)
    have hlt : x k₀ < 0 := lt_of_le_of_ne hle hk₀
    have := hx k₀ hk₀
    rw [abs_of_neg hlt] at this
    linarith
  -- partial sums drop by at least `δ` across `2 t` places
  have hdrop : ∀ i ∈ Ico (N + 1) (N + 1 + t),
      ∑ n ∈ range (i + 2 * t + 1), x n ≤ ∑ n ∈ range (i + 1), x n - δ := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    have hsplit : ∑ n ∈ range (i + 2 * t + 1), x n
        = ∑ n ∈ range (i + 1), x n + ∑ n ∈ Ico (i + 1) (i + 2 * t + 1), x n := by
      rw [sum_Ico_eq_sub _ (by omega)]
      ring
    have hk₀mem : k₀ ∈ Ico (i + 1) (i + 2 * t + 1) := mem_Ico.2 ⟨by omega, by omega⟩
    have hrest : ∑ n ∈ Ico (i + 1) (i + 2 * t + 1), x n ≤ x k₀ := by
      rw [← add_sum_erase _ _ hk₀mem]
      have : ∑ n ∈ (Ico (i + 1) (i + 2 * t + 1)).erase k₀, x n ≤ 0 :=
        sum_nonpos fun n hn ↦ by
          have hn' := mem_Ico.1 (mem_of_mem_erase hn)
          exact hcon n (by omega) (by omega)
      linarith
    rw [hsplit]
    linarith
  have hC : ∑ i ∈ Ico (N + 1 + 2 * t) (N + 1 + 2 * t + t), ∑ n ∈ range (i + 1), x n
      ≤ ∑ i ∈ Ico (N + 1) (N + 1 + t), ∑ n ∈ range (i + 1), x n - t * δ := by
    have e := sum_Ico_add' (fun i ↦ ∑ n ∈ range (i + 1), x n) (N + 1) (N + 1 + t) (2 * t)
    rw [show N + 1 + t + 2 * t = N + 1 + 2 * t + t by ring] at e
    rw [← e]
    calc ∑ i ∈ Ico (N + 1) (N + 1 + t), ∑ n ∈ range (i + 2 * t + 1), x n
        ≤ ∑ i ∈ Ico (N + 1) (N + 1 + t), (∑ n ∈ range (i + 1), x n - δ) := sum_le_sum hdrop
      _ = _ := by
          rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 2
          push_cast [show N + 1 + t - (N + 1) = t by omega]
          ring
  -- the window estimate contradicts the drop
  have hA := hm₀ (N + 1) (by omega) t
  have hC' := hm₀ (N + 1 + 2 * t) (by omega) t
  push_cast at hA hC'
  rw [abs_le] at hA hC'
  have hδt : η₁ * δ * N / 8 ≤ t * δ := by nlinarith
  nlinarith

end Funktor.P28
