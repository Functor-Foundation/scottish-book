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

public import FormalConjecturesForMathlib.Data.Set.DensityLacunary

/-!
# Convergence along a set of natural density one and strong Cesàro convergence

For a sequence `x : ℕ → α` in a pseudometric space and `L : α`, consider the three conditions

1. (strong Cesàro convergence) `(1/n) ∑_{k<n} dist (x k) L → 0`;
2. (statistical convergence) for every `ε > 0`, the set `{k | ε ≤ dist (x k) L}` has natural
   density `0`;
3. (density-one convergence) `x` tends to `L` along some set `S ⊆ ℕ` of natural density `1`.

We prove `1 → 2` (Markov's inequality), `2 ↔ 3` (a diagonal choice of `S`) and, for bounded
distances, `2 → 1`.

## Main statements

* `Nat.hasDensity_one_iff_compl`: `S` has density `1` iff its complement has density `0`;
* `Nat.hasDensity_zero_of_tendsto_cesaro`: `1 → 2`;
* `Nat.exists_hasDensity_zero_iUnion_inter_Ici`: a diagonal union of tails of a monotone family
  of density-zero sets has density `0`, from uniform thresholds
  (`Nat.exists_forall_ge_card_div_lt_inv`), the largest scale active below `n`
  (`Nat.le_findGreatest_and_apply_lt`) and the inclusion of the union below `n` in one set of the
  family (`Nat.mem_findGreatest_of_mem_iUnion_inter_Ici`);
* `Nat.tendsto_inf_principal_compl_iUnion_inter_Ici`: `x` tends to `L` off such a union of tails
  of the sets `{k | r m ≤ dist (x k) L}` with `r m → 0`;
* `Nat.exists_hasDensity_one_tendsto_of_hasDensity_zero`: `2 → 3`;
* `Nat.hasDensity_zero_of_hasDensity_one_tendsto`: `3 → 2`;
* `Nat.tendsto_cesaro_of_hasDensity_zero`: `2 → 1` for bounded distances, by splitting the sum
  at a threshold (`Nat.sum_range_le_mul_add_mul_card`) and comparing the two parts
  (`Nat.mul_lt_mul_of_div_lt_div_add_one`);
* `Nat.exists_hasDensity_one_tendsto_of_tendsto_cesaro` and
  `Nat.tendsto_cesaro_of_hasDensity_one_tendsto`: the composites `1 → 3` and `3 → 1`.
-/

@[expose] public section

open Filter Topology Finset

namespace Nat

/-- The number of elements of `{k | P k}` below `n`, as a `Finset` count. -/
theorem ncard_setOf_inter_Iio (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ({k | P k} ∩ Set.Iio n).ncard = #{k ∈ range n | P k} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp [and_comm]

/-- `{k | P k}` has natural density `0` iff the proportion of `k < n` with `P k` tends to `0`. -/
theorem hasDensity_zero_setOf_iff (P : ℕ → Prop) [DecidablePred P] :
    {k | P k}.HasDensity 0 ↔
      Tendsto (fun n : ℕ ↦ (#{k ∈ range n | P k} : ℝ) / n) atTop (𝓝 0) := by
  simp only [Set.HasDensity, partialDensity_univ, ncard_setOf_inter_Iio]

/-- A set of natural numbers has density `1` iff its complement has density `0`. -/
theorem hasDensity_one_iff_compl {S : Set ℕ} : S.HasDensity 1 ↔ Sᶜ.HasDensity 0 :=
  ⟨fun h ↦ by simpa using h.compl, fun h ↦ by simpa using h.compl⟩

variable {α : Type*} [PseudoMetricSpace α] {x : ℕ → α} {L : α}

/-- Markov's inequality: if `(1/n) ∑_{k<n} dist (x k) L → 0`, then for every `ε > 0` the set of
`k` with `ε ≤ dist (x k) L` has natural density `0`. -/
theorem hasDensity_zero_of_tendsto_cesaro
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, dist (x k) L) / n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : {k | ε ≤ dist (x k) L}.HasDensity 0 := by
  classical
  rw [hasDensity_zero_setOf_iff]
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (by simpa using h.div_const ε)
  rw [div_div, mul_comm, ← div_div]
  gcongr
  rw [le_div_iff₀ hε, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_mul]
  gcongr with k
  split_ifs with hk
  · simpa using hk
  · simp

/-- Uniform thresholds for sets of density zero: if every `A m` has natural density `0`, then
there are `N₀ m` such that for `n ≥ N₀ m` the proportion of `k < n` in `A m` is below
`1 / (m + 1)`. -/
theorem exists_forall_ge_card_div_lt_inv {A : ℕ → Set ℕ} [∀ m, DecidablePred (· ∈ A m)]
    (h : ∀ m, (A m).HasDensity 0) :
    ∃ N₀ : ℕ → ℕ, ∀ m n, N₀ m ≤ n → (#{k ∈ range n | k ∈ A m} : ℝ) / n < ((m : ℝ) + 1)⁻¹ := by
  have hev (m : ℕ) : ∀ᶠ n in atTop, (#{k ∈ range n | k ∈ A m} : ℝ) / n < ((m : ℝ) + 1)⁻¹ :=
    ((hasDensity_zero_setOf_iff (· ∈ A m)).1 (h m)).eventually (gt_mem_nhds (by positivity))
  choose N₀ hN₀ using fun m ↦ eventually_atTop.1 (hev m)
  exact ⟨N₀, hN₀⟩

/-- The largest scale active below `n`: if `m ≤ N m` for all `m` and `N M < n`, then
`m₀ = Nat.findGreatest (N · < n) n` satisfies `M ≤ m₀` and `N m₀ < n`. -/
theorem le_findGreatest_and_apply_lt {N : ℕ → ℕ} (hN : ∀ m, m ≤ N m) {M n : ℕ} (hM : N M < n) :
    M ≤ Nat.findGreatest (fun m ↦ N m < n) n ∧ N (Nat.findGreatest (fun m ↦ N m < n) n) < n :=
  ⟨Nat.le_findGreatest ((hN M).trans hM.le) hM,
    Nat.findGreatest_spec (P := fun m ↦ N m < n) ((hN M).trans hM.le) hM⟩

/-- Below `n`, a diagonal union of tails of a monotone family lies in one set of the family: if
`m ≤ N m` for all `m`, every `k < n` in `⋃ m, A m ∩ [N m, ∞)` lies in
`A (Nat.findGreatest (N · < n) n)`. -/
theorem mem_findGreatest_of_mem_iUnion_inter_Ici {A : ℕ → Set ℕ} (hA : Monotone A)
    {N : ℕ → ℕ} (hN : ∀ m, m ≤ N m) {n k : ℕ} (hkn : k < n)
    (hk : k ∈ ⋃ m, A m ∩ Set.Ici (N m)) : k ∈ A (Nat.findGreatest (fun m ↦ N m < n) n) := by
  obtain ⟨m, hmk, hkm : N m ≤ k⟩ := Set.mem_iUnion.1 hk
  exact hA (Nat.le_findGreatest (by have := hN m; omega) (by omega)) hmk

/-- A diagonal union of tails: if `A : ℕ → Set ℕ` is a monotone family of sets of natural density
`0`, then there are thresholds `N m` such that `⋃ m, A m ∩ [N m, ∞)` still has natural density
`0`. -/
theorem exists_hasDensity_zero_iUnion_inter_Ici {A : ℕ → Set ℕ} (hA : Monotone A)
    (h : ∀ m, (A m).HasDensity 0) :
    ∃ N : ℕ → ℕ, (⋃ m, A m ∩ Set.Ici (N m)).HasDensity 0 := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_forall_ge_card_div_lt_inv h
  refine ⟨fun m ↦ max (N₀ m) m, ?_⟩
  rw [← Set.ofPred_mem_eq (s := ⋃ m, _), hasDensity_zero_setOf_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨max (N₀ M) M + 1, fun n hn ↦ ?_⟩
  have hN : ∀ m, m ≤ max (N₀ m) m := fun m ↦ le_max_right _ _
  obtain ⟨hMm, hmn⟩ := le_findGreatest_and_apply_lt hN (M := M) (n := n) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc _ ≤ (#{k ∈ range n | k ∈ A (Nat.findGreatest (fun m ↦ max (N₀ m) m < n) n)} : ℝ) / n := by
        refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
        exact_mod_cast card_le_card fun k hk ↦ by
          simp only [mem_filter, mem_range] at hk ⊢
          exact ⟨hk.1, mem_findGreatest_of_mem_iUnion_inter_Ici hA hN hk.1 hk.2⟩
    _ < _ := hN₀ _ n ((le_max_left _ _).trans hmn.le)
    _ ≤ ((M : ℝ) + 1)⁻¹ := by gcongr
    _ < ε := by simpa [one_div] using hM

/-- If `r m → 0` and `N : ℕ → ℕ` are arbitrary thresholds, then `x` tends to `L` along the
complement of the diagonal union of tails `⋃ m, {k | r m ≤ dist (x k) L} ∩ [N m, ∞)`. -/
theorem tendsto_inf_principal_compl_iUnion_inter_Ici {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (N : ℕ → ℕ) :
    Tendsto x (atTop ⊓ 𝓟 (⋃ m, {k | r m ≤ dist (x k) L} ∩ Set.Ici (N m))ᶜ) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  rw [eventually_inf_principal, eventually_atTop]
  refine ⟨N M, fun k hk hkS ↦ ?_⟩
  have hkM : ¬r M ≤ dist (x k) L := fun hkA ↦ hkS (Set.mem_iUnion.2 ⟨M, hkA, hk⟩)
  exact (not_le.1 hkM).trans hM

/-- A diagonal choice: if for every `ε > 0` the set of `k` with `ε ≤ dist (x k) L` has natural
density `0`, then `x` tends to `L` along a set of natural density `1`. -/
theorem exists_hasDensity_one_tendsto_of_hasDensity_zero
    (h : ∀ ε > 0, {k | ε ≤ dist (x k) L}.HasDensity 0) :
    ∃ S : Set ℕ, S.HasDensity 1 ∧ Tendsto x (atTop ⊓ 𝓟 S) (𝓝 L) := by
  obtain ⟨N, hN⟩ := exists_hasDensity_zero_iUnion_inter_Ici
    (A := fun m : ℕ ↦ {k | ((m : ℝ) + 1)⁻¹ ≤ dist (x k) L})
    (fun m m' hmm' k (hk : _ ≤ _) ↦ show ((m' : ℝ) + 1)⁻¹ ≤ _ from le_trans (by gcongr) hk)
    fun m ↦ h _ (by positivity)
  refine ⟨_, by rwa [hasDensity_one_iff_compl, compl_compl], ?_⟩
  exact tendsto_inf_principal_compl_iUnion_inter_Ici
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) N

/-- If `x` tends to `L` along a set of natural density `1`, then for every `ε > 0` the set of `k`
with `ε ≤ dist (x k) L` has natural density `0`. -/
theorem hasDensity_zero_of_hasDensity_one_tendsto {S : Set ℕ} (hS : S.HasDensity 1)
    (h : Tendsto x (atTop ⊓ 𝓟 S) (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    {k | ε ≤ dist (x k) L}.HasDensity 0 := by
  classical
  rw [hasDensity_one_iff_compl, ← Set.ofPred_mem_eq (s := Sᶜ), hasDensity_zero_setOf_iff] at hS
  rw [hasDensity_zero_setOf_iff]
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_inf_principal.1 (Metric.tendsto_nhds.1 h ε hε))
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).add hS
  rw [zero_add] at hlim
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  rw [← add_div]
  gcongr
  have hsub : {k ∈ range n | ε ≤ dist (x k) L} ⊆ range K ∪ {k ∈ range n | k ∈ Sᶜ} := by
    intro k hk
    simp only [mem_filter, mem_range, mem_union, Set.mem_compl_iff] at hk ⊢
    by_contra hcon
    push Not at hcon
    exact (hK k hcon.1 (hcon.2 hk.1)).not_ge hk.2
  calc (#{k ∈ range n | ε ≤ dist (x k) L} : ℝ) ≤ #(range K ∪ {k ∈ range n | k ∈ Sᶜ}) := by
        exact_mod_cast card_le_card hsub
    _ ≤ #(range K) + #{k ∈ range n | k ∈ Sᶜ} := by exact_mod_cast card_union_le _ _
    _ = K + #{k ∈ range n | k ∈ Sᶜ} := by rw [card_range]

/-- Splitting a sum at a threshold `δ ≥ 0`: if `f k ≤ C` for all `k`, then
`∑_{k<n} f k ≤ n δ + C · #{k < n | δ ≤ f k}`. -/
theorem sum_range_le_mul_add_mul_card {f : ℕ → ℝ} {C δ : ℝ} (hf : ∀ k, f k ≤ C) (hδ : 0 ≤ δ)
    (n : ℕ) [DecidablePred fun k ↦ δ ≤ f k] :
    ∑ k ∈ range n, f k ≤ n * δ + C * #{k ∈ range n | δ ≤ f k} := by
  calc ∑ k ∈ range n, f k
      ≤ ∑ k ∈ range n, (δ + C * (if δ ≤ f k then 1 else 0)) := by
        gcongr with k
        split_ifs with hk
        · linarith [hf k]
        · push Not at hk; simp; linarith
    _ = n * δ + C * #{k ∈ range n | δ ≤ f k} := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← sum_boole]

/-- If the proportion `c / n` is below `δ / (C + 1)` with `C, c ≥ 0` and `n > 0`, then
`C c < n δ`. -/
theorem mul_lt_mul_of_div_lt_div_add_one {C c δ n : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hn : 0 < n)
    (h : c / n < δ / (C + 1)) : C * c < n * δ := by
  have h1 : c < δ / (C + 1) * n := by rwa [div_lt_iff₀ hn] at h
  calc C * c ≤ (C + 1) * c := by gcongr; linarith
    _ < (C + 1) * (δ / (C + 1) * n) := by gcongr
    _ = n * δ := by field_simp

/-- For bounded distances, if for every `ε > 0` the set of `k` with `ε ≤ dist (x k) L` has natural
density `0`, then `(1/n) ∑_{k<n} dist (x k) L → 0`. -/
theorem tendsto_cesaro_of_hasDensity_zero {C : ℝ} (hC : ∀ k, dist (x k) L ≤ C)
    (h : ∀ ε > 0, {k | ε ≤ dist (x k) L}.HasDensity 0) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, dist (x k) L) / n) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    ((hasDensity_zero_setOf_iff _).1 (h (ε / 2) (by positivity))) (ε / 2 / (C + 1))
    (by positivity)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn0]
  linarith [sum_range_le_mul_add_mul_card (f := fun k ↦ dist (x k) L) hC
    (by positivity : (0 : ℝ) ≤ ε / 2) n,
    mul_lt_mul_of_div_lt_div_add_one hC0 (Nat.cast_nonneg _) hn0 hb]

/-- If `(1/n) ∑_{k<n} dist (x k) L → 0`, then `x` tends to `L` along a set of natural
density `1`. -/
theorem exists_hasDensity_one_tendsto_of_tendsto_cesaro
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, dist (x k) L) / n) atTop (𝓝 0)) :
    ∃ S : Set ℕ, S.HasDensity 1 ∧ Tendsto x (atTop ⊓ 𝓟 S) (𝓝 L) :=
  exists_hasDensity_one_tendsto_of_hasDensity_zero fun _ hε ↦
    hasDensity_zero_of_tendsto_cesaro h hε

/-- For bounded distances, if `x` tends to `L` along a set of natural density `1`, then
`(1/n) ∑_{k<n} dist (x k) L → 0`. -/
theorem tendsto_cesaro_of_hasDensity_one_tendsto {C : ℝ} (hC : ∀ k, dist (x k) L ≤ C)
    {S : Set ℕ} (hS : S.HasDensity 1) (h : Tendsto x (atTop ⊓ 𝓟 S) (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, dist (x k) L) / n) atTop (𝓝 0) :=
  tendsto_cesaro_of_hasDensity_zero hC fun _ hε ↦
    hasDensity_zero_of_hasDensity_one_tendsto hS h hε

end Nat
