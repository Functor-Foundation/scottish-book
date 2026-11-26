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
import Funktor.P28.Cesaro
import Funktor.P28.Accessible

/-!
# Long gaps of zero terms

A sequence `x` *has long gaps* if for some `η > 0` there are arbitrarily large `N` such that
`x k = 0` for `N < k < M` with `M ≥ (1 + η) N`. Along such gaps the partial sums of a
`C₁`-summable series tend to its `C₁`-sum (`tendsto_partialSum_of_gaps`, Lemma 1 of Bagemihl and
Erdős), hence every `C₁`-sum of a rearrangement with long gaps is initially accessible
(`initAcc_of_hasGaps`, their Lemma 2).
-/

open Finset Filter Topology

namespace Funktor.P28

/-- `x` has long gaps of zeros: for some `η > 0`, arbitrarily far there is `N` with `x k = 0` for
`N < k < M` and `(1 + η) N ≤ M`. -/
def HasGaps (x : ℕ → ℝ) : Prop :=
  ∃ η > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ M : ℕ, (1 + η) * (N : ℝ) ≤ (M : ℝ) ∧
    ∀ k, N < k → k < M → x k = 0

/-- Along long gaps of zeros, partial sums of a `C₁`-summable series tend to its `C₁`-sum. -/
theorem tendsto_partialSum_of_gaps {a : ℕ → ℝ} {α : ℝ} (h : Tendsto (cesaroMean a) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) {N M : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hM : ∀ j, (1 + η) * N j ≤ M j) (hzero : ∀ j k, N j < k → k < M j → a k = 0) :
    Tendsto (fun j ↦ ∑ n ∈ range (N j + 1), a n) atTop (𝓝 α) := by
  set S : ℕ → ℝ := fun k ↦ ∑ n ∈ range (k + 1), a n with hS
  have hNM : ∀ j, N j ≤ M j := fun j ↦ by
    have : (N j : ℝ) ≤ M j := le_trans (by nlinarith [(Nat.cast_nonneg (N j) : (0 : ℝ) ≤ N j)])
      (hM j)
    exact_mod_cast this
  have hMt : Tendsto M atTop atTop := tendsto_atTop_mono hNM hN
  -- partial sums are constant on the gap
  have hconst : ∀ j k, N j ≤ k → k < M j → S k = S (N j) := by
    intro j k hk hkM
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hS] at ih ⊢
      simp only at ih ⊢
      rw [sum_range_succ, ih (by omega), hzero j (k + 1) (by omega) hkM, add_zero]
  -- the identity `M c_M = N c_N + (M - N) S_N`
  have hid : ∀ j, (M j : ℝ) * cesaroMean a (M j) =
      N j * cesaroMean a (N j) + ((M j : ℝ) - N j) * S (N j) := by
    intro j
    rw [← sum_range_partialSum_eq, ← sum_range_partialSum_eq,
      ← sum_range_add_sum_Ico _ (hNM j)]
    rw [sum_congr rfl fun k hk ↦ hconst j k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2]
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hNM j)]
  set C : ℝ := (1 + η) / η + 1 / η
  have hbound : ∀ j, 1 ≤ N j → |S (N j) - α| ≤
      C * (|cesaroMean a (M j) - α| + |cesaroMean a (N j) - α|) := by
    intro j hj
    have hN0 : (0 : ℝ) < N j := by exact_mod_cast hj
    have hgap : η * N j ≤ (M j : ℝ) - N j := by linarith [hM j]
    have hpos : (0 : ℝ) < (M j : ℝ) - N j := lt_of_lt_of_le (by positivity) hgap
    have hkey : ((M j : ℝ) - N j) * (S (N j) - α) =
        M j * (cesaroMean a (M j) - α) - N j * (cesaroMean a (N j) - α) := by
      linear_combination (-1 : ℝ) * hid j
    have h1 : (M j : ℝ) ≤ (1 + η) / η * ((M j : ℝ) - N j) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]; nlinarith [hM j]
    have h2 : (N j : ℝ) ≤ 1 / η * ((M j : ℝ) - N j) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hη]; linarith
    have habs : ((M j : ℝ) - N j) * |S (N j) - α| ≤
        ((M j : ℝ) - N j) * (C * (|cesaroMean a (M j) - α| + |cesaroMean a (N j) - α|)) := by
      rw [← abs_of_pos hpos, ← abs_mul, hkey, abs_of_pos hpos]
      calc |(M j : ℝ) * (cesaroMean a (M j) - α) - N j * (cesaroMean a (N j) - α)|
          ≤ M j * |cesaroMean a (M j) - α| + N j * |cesaroMean a (N j) - α| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        _ ≤ (1 + η) / η * ((M j : ℝ) - N j) * |cesaroMean a (M j) - α| +
              1 / η * ((M j : ℝ) - N j) * |cesaroMean a (N j) - α| :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        _ ≤ ((M j : ℝ) - N j) * (C * (|cesaroMean a (M j) - α| + |cesaroMean a (N j) - α|)) := by
            have := abs_nonneg (cesaroMean a (M j) - α)
            have := abs_nonneg (cesaroMean a (N j) - α)
            have : 0 ≤ 1 / η := by positivity
            have : 0 ≤ (1 + η) / η := by positivity
            nlinarith
    exact le_of_mul_le_mul_left habs hpos
  have hM' : Tendsto (fun j ↦ |cesaroMean a (M j) - α|) atTop (𝓝 0) := by
    have := (h.comp hMt).sub_const α
    simpa using this.abs
  have hN' : Tendsto (fun j ↦ |cesaroMean a (N j) - α|) atTop (𝓝 0) := by
    have := (h.comp hN).sub_const α
    simpa using this.abs
  have hR : Tendsto (fun j ↦ C * (|cesaroMean a (M j) - α| + |cesaroMean a (N j) - α|))
      atTop (𝓝 0) := by simpa using (hM'.add hN').const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun j ↦ norm_nonneg _) ?_ hR
  filter_upwards [hN.eventually_ge_atTop 1] with j hj
  exact hbound j hj

/-- A `C₁`-sum of a rearrangement with long gaps is initially accessible. -/
theorem initAcc_of_hasGaps {a : ℕ → ℝ} {α : ℝ} {π : Equiv.Perm ℕ}
    (h : Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 α)) (hg : HasGaps (a ∘ π)) : InitAcc a α := by
  obtain ⟨η, hη, hgap⟩ := hg
  choose N hN M hM hzero using hgap
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hlim := tendsto_partialSum_of_gaps h hη hNt hM hzero
  intro ε hε n
  -- indices `π⁻¹ k` for `k < n` are eventually covered
  obtain ⟨K, hK⟩ : ∃ K, ∀ k < n, π.symm k < K := by
    refine ⟨(range n).sup (fun k ↦ π.symm k) + 1, fun k hk ↦ Nat.lt_succ_of_le ?_⟩
    exact le_sup (f := fun k ↦ π.symm k) (mem_range.2 hk)
  obtain ⟨j, hj1, hj2⟩ := ((hlim.eventually (Metric.ball_mem_nhds α hε)).and
    (hNt.eventually_ge_atTop K)).exists
  refine ⟨(range (N j + 1)).image π, fun k hk ↦ ?_, ?_⟩
  · refine mem_image.2 ⟨π.symm k, mem_range.2 ?_, π.apply_symm_apply k⟩
    have := hK k (mem_range.1 hk); omega
  · rw [sum_image (fun x _ y _ hxy ↦ π.injective hxy)]
    simpa [Real.dist_eq] using hj1

end Funktor.P28
