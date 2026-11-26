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
import FormalConjecturesForMathlib.Topology.Algebra.InfiniteSum.NonnegSubsums

/-!
# Tools for the case of small terms

* `summable_of_nonneg_of_tendsto_cesaroMean`: a `C₁`-summable series of nonnegative terms is
  convergent;
* from the library (`Topology/Algebra/InfiniteSum/NonnegSubsums`):
  `exists_disjoint_sum_gt_of_not_summable` (a divergent series of nonnegative terms has finite
  subsums beyond any finite set of indices exceeding any bound) and
  `Finset.exists_subset_sum_mem_Ico` (from finitely many terms in `(0, ε)` whose sum is at least
  `t ≥ 0` one can select some whose sum lies in `[t, t + ε)`).
-/

open Finset Filter Topology

namespace Funktor.P28

/-- A `C₁`-summable series of nonnegative terms is convergent. -/
theorem summable_of_nonneg_of_tendsto_cesaroMean {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {σ : ℝ}
    (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) : Summable x := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds (lt_add_one σ)))
  refine summable_of_sum_range_le hx (c := 2 * (σ + 1)) fun N ↦ ?_
  set K := max (max K₀ N) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKN : N ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKK₀ : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : cesaroMean x (2 * K) ≤ σ + 1 := hK₀ _ (by omega)
  have h2 := sum_range_partialSum_eq x (2 * K)
  have h3 : (K : ℝ) * ∑ i ∈ range N, x i ≤ ∑ M ∈ range (2 * K), ∑ n ∈ range (M + 1), x n := by
    calc (K : ℝ) * ∑ i ∈ range N, x i = ∑ _M ∈ Ico K (2 * K), ∑ i ∈ range N, x i := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 1
          push_cast [show 2 * K - K = K by omega]
          ring
      _ ≤ ∑ M ∈ Ico K (2 * K), ∑ n ∈ range (M + 1), x n := by
          refine sum_le_sum fun M hM ↦ ?_
          refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ?_) fun i _ _ ↦ hx i
          have := (mem_Ico.1 hM).1
          omega
      _ ≤ ∑ M ∈ range (2 * K), ∑ n ∈ range (M + 1), x n := by
          refine sum_le_sum_of_subset_of_nonneg (fun M hM ↦ ?_) fun M _ _ ↦
            sum_nonneg fun n _ ↦ hx n
          exact mem_range.2 (mem_Ico.1 hM).2
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  rw [h2] at h3
  push_cast at h3
  have h4 : (K : ℝ) * ∑ i ∈ range N, x i ≤ K * (2 * (σ + 1)) := by nlinarith
  exact le_of_mul_le_mul_left h4 hKpos

end Funktor.P28
