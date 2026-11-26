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
import FormalConjecturesForMathlib.Logic.Equiv.PrefixChain

/-!
# The greedy construction with zero fillers

If a real sequence has infinitely many zero terms, every initially accessible number is the
`C₁`-sum of some rearrangement (`mem_rearrSums_of_initAcc`; Lemma 3 of Bagemihl and Erdős,
*Rearrangements of `C₁`-summable series*, Acta Math. 92 (1954)).

The rearrangement is built in stages. In advance we fix finite sets `F 0 ⊆ F 1 ⊆ ⋯` with
`{0, …, k} ⊆ F k` and `|∑_{F k} a - α| < 1 / (k + 1)`. At stage `k` we append the unused
indices of `F k` and then a long block of unused zero terms. During the block the partial sums
equal `∑_{F k} a`, and the block is so long that the earlier partial sums and the excursion of
the partial sums at the next stage are negligible in the mean.
-/

open Finset Filter Topology

namespace Funktor.P28

/-! ### Means controlled stage by stage -/

/-- If the mean deviation of `S` from `α` over the first `N` terms is at most `2 / (k + 1)`
whenever `N` lies in the `k`-th stage `[p (k + 1), p (k + 2))`, the means of `S` tend to `α`. -/
theorem tendsto_mean_of_stages {S : ℕ → ℝ} {α : ℝ} {p : ℕ → ℕ} (hmono : Monotone p)
    (hp : ∀ k, k ≤ p k)
    (hb : ∀ k N, p (k + 1) ≤ N → N < p (k + 2) →
      ∑ M ∈ range N, |S M - α| ≤ 2 / ((k : ℝ) + 1) * N) :
    Tendsto (fun N : ℕ ↦ (∑ M ∈ range N, S M) / N) atTop (𝓝 α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨p (K + 1) + 1, fun N hN ↦ ?_⟩
  have hex : ∃ j, N < p j := ⟨N + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hp _)⟩
  have hNj' : N < p (Nat.find hex) := Nat.find_spec hex
  have hlt' : ∀ i < Nat.find hex, p i ≤ N := fun i hi ↦ not_lt.1 (Nat.find_min hex hi)
  have hjK : K + 2 ≤ Nat.find hex := by
    by_contra hcon
    have : p (Nat.find hex) ≤ p (K + 1) := hmono (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 2 := ⟨Nat.find hex - 2, by omega⟩
  rw [hk] at hNj' hlt' hjK
  have hNj := hNj'
  have hlt := hlt'
  have hkK : K ≤ k := by omega
  have hN1 : p (k + 1) ≤ N := hlt (k + 1) (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum := hb k N hN1 hNj
  have hkK' : 2 / ((k : ℝ) + 1) ≤ 2 / ((K : ℝ) + 1) := by
    gcongr
  rw [Real.dist_eq]
  have heq : (∑ M ∈ range N, S M) / N - α = (∑ M ∈ range N, (S M - α)) / N := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  calc |∑ M ∈ range N, (S M - α)| ≤ ∑ M ∈ range N, |S M - α| := abs_sum_le_sum_abs _ _
    _ ≤ 2 / ((k : ℝ) + 1) * N := hsum
    _ ≤ 2 / ((K : ℝ) + 1) * N := mul_le_mul_of_nonneg_right hkK' hNpos.le
    _ < ε * N := by
        refine mul_lt_mul_of_pos_right ?_ hNpos
        have : 2 / ((K : ℝ) + 1) = 2 * (1 / ((K : ℝ) + 1)) := by ring
        rw [this]
        linarith

/-! ### Sums over lists padded with zeros -/

/-- The sum over a list without duplicates that contains `F` and otherwise only zeros of `f`. -/
theorem sum_map_eq_of_subset {L : List ℕ} (hL : L.Nodup) {F : Finset ℕ} (f : ℕ → ℝ)
    (hF : F ⊆ L.toFinset) (hz : ∀ i ∈ L, i ∈ F ∨ f i = 0) : (L.map f).sum = ∑ i ∈ F, f i := by
  rw [← List.sum_toFinset f hL]
  refine (sum_subset hF fun i hi hiF ↦ ?_).symm
  rcases hz i (List.mem_toFinset.1 hi) with h | h
  · exact absurd h hiF
  · exact h

/-- Fixed in advance: an increasing chain of finite sets approximating `α`. -/
theorem exists_finset_chain {a : ℕ → ℝ} {α : ℝ} (h : InitAcc a α) :
    ∃ F : ℕ → Finset ℕ, (∀ k, F k ⊆ F (k + 1)) ∧ (∀ k, range (k + 1) ⊆ F k) ∧
      ∀ k, |∑ i ∈ F k, a i - α| < 1 / ((k : ℝ) + 1) := by
  have h' : ∀ k n : ℕ, ∃ F : Finset ℕ, range n ⊆ F ∧ |∑ i ∈ F, a i - α| < 1 / ((k : ℝ) + 1) :=
    fun k n ↦ h _ (by positivity) n
  choose G hGr hGa using h'
  let F : ℕ → Finset ℕ := fun k ↦ Nat.rec (G 0 1) (fun k Fk ↦ G (k + 1) (Fk.sup id + k + 2)) k
  have hF0 : F 0 = G 0 1 := rfl
  have hFs : ∀ k, F (k + 1) = G (k + 1) ((F k).sup id + k + 2) := fun _ ↦ rfl
  refine ⟨F, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hFs]
    exact (Finset.subset_range_sup_succ _).trans ((range_subset_range.2 (by omega)).trans (hGr _ _))
  · cases k with
    | zero => rw [hF0]; exact hGr 0 1
    | succ k => rw [hFs]; exact (range_subset_range.2 (by omega)).trans (hGr _ _)
  · cases k with
    | zero => rw [hF0]; exact hGa 0 1
    | succ k => rw [hFs]; exact hGa _ _

/-- Finitely many fresh zero terms beyond any bound. -/
theorem exists_zero_block {a : ℕ → ℝ} (hz : {i | a i = 0}.Infinite) (m b : ℕ) :
    ∃ t : Finset ℕ, (∀ i ∈ t, a i = 0 ∧ m < i) ∧ t.card = b := by
  have hinf : {i | a i = 0 ∧ m < i}.Infinite := by
    refine (hz.sdiff (Set.finite_Iic m)).mono ?_
    rintro i ⟨h1, h2⟩
    exact ⟨h1, not_le.1 h2⟩
  obtain ⟨t, ht, htc⟩ := hinf.exists_subset_card_eq b
  exact ⟨t, fun i hi ↦ ht hi, htc⟩

/-! ### The construction -/

/-- The new indices of stage `k`: the unused elements of `F k`. -/
noncomputable def newPart (F : ℕ → Finset ℕ) (k : ℕ) (L : List ℕ) : List ℕ :=
  L ++ (F k \ L.toFinset).toList

/-- One stage: append the unused elements of `F k`, then a block of fresh zeros whose length
`b k q` may depend on the length `q` reached so far. -/
noncomputable def stage (F : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℕ) (b : ℕ → ℕ → ℕ) (k : ℕ)
    (L : List ℕ) : List ℕ :=
  newPart F k L ++ (T ((newPart F k L).toFinset.sup id) (b k (newPart F k L).length)).toList

/-- The lists after the stages. -/
noncomputable def chain (F : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℕ) (b : ℕ → ℕ → ℕ) :
    ℕ → List ℕ
  | 0 => []
  | k + 1 => stage F T b k (chain F T b k)

section Chain

variable {a : ℕ → ℝ} {F : ℕ → Finset ℕ} {T : ℕ → ℕ → Finset ℕ} {b : ℕ → ℕ → ℕ}

lemma chain_succ (k : ℕ) :
    chain F T b (k + 1) = newPart F k (chain F T b k) ++
      (T ((newPart F k (chain F T b k)).toFinset.sup id)
        (b k (newPart F k (chain F T b k)).length)).toList := rfl

lemma nodup_newPart {L : List ℕ} (hL : L.Nodup) (k : ℕ) : (newPart F k L).Nodup := by
  rw [newPart, List.nodup_append]
  refine ⟨hL, nodup_toList _, fun x hx y hy hxy ↦ ?_⟩
  subst hxy
  rw [mem_toList, Finset.mem_sdiff, List.mem_toFinset] at hy
  exact hy.2 hx

lemma nodup_chain (hT : ∀ m c, ∀ i ∈ T m c, a i = 0 ∧ m < i) (k : ℕ) :
    (chain F T b k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [chain_succ, List.nodup_append]
    refine ⟨nodup_newPart ih k, nodup_toList _, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    have h1 := (hT _ _ x (mem_toList.1 hy)).2
    have h2 : x ≤ (newPart F k (chain F T b k)).toFinset.sup id :=
      le_sup (f := id) (List.mem_toFinset.2 hx)
    omega

lemma prefix_chain (k : ℕ) : chain F T b k <+: chain F T b (k + 1) := by
  rw [chain_succ, newPart]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

lemma subset_newPart (k : ℕ) (L : List ℕ) : F k ⊆ (newPart F k L).toFinset := by
  intro i hi
  rw [newPart, List.toFinset_append, mem_union]
  by_cases h : i ∈ L.toFinset
  · exact Or.inl h
  · exact Or.inr (List.mem_toFinset.2 (mem_toList.2 (Finset.mem_sdiff.2 ⟨hi, h⟩)))

lemma subset_chain_succ (k : ℕ) : F k ⊆ (chain F T b (k + 1)).toFinset := by
  rw [chain_succ, List.toFinset_append]
  exact (subset_newPart k _).trans subset_union_left

lemma mem_chain_succ (hmono : ∀ k, F k ⊆ F (k + 1))
    (hT : ∀ m c, ∀ i ∈ T m c, a i = 0 ∧ m < i) (k : ℕ) :
    ∀ i ∈ chain F T b (k + 1), i ∈ F k ∨ a i = 0 := by
  induction k with
  | zero =>
    intro i hi
    rw [chain_succ, List.mem_append, newPart, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · simp [chain] at hi
    · exact Or.inl (Finset.mem_sdiff.1 (mem_toList.1 hi)).1
    · exact Or.inr (hT _ _ i (mem_toList.1 hi)).1
  | succ k ih =>
    intro i hi
    rw [chain_succ, List.mem_append, newPart, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · rcases ih i hi with h | h
      · exact Or.inl (hmono k h)
      · exact Or.inr h
    · exact Or.inl (Finset.mem_sdiff.1 (mem_toList.1 hi)).1
    · exact Or.inr (hT _ _ i (mem_toList.1 hi)).1

lemma length_chain_succ (hTc : ∀ m c, (T m c).card = c) (k : ℕ) :
    (chain F T b (k + 1)).length =
      (newPart F k (chain F T b k)).length + b k (newPart F k (chain F T b k)).length := by
  rw [chain_succ, List.length_append, length_toList, hTc]

lemma length_newPart_le (k : ℕ) (L : List ℕ) :
    (newPart F k L).length ≤ L.length + (F k).card := by
  rw [newPart, List.length_append, length_toList]
  exact Nat.add_le_add_left (card_le_card sdiff_subset) _

end Chain

/-! ### The main lemma -/

/-- **Lemma 3 of Bagemihl–Erdős.** If `a` has infinitely many zero terms, every initially
accessible number is the `C₁`-sum of a rearrangement of `∑ a n`. -/
theorem mem_rearrSums_of_initAcc {a : ℕ → ℝ} {α : ℝ} (hz : {i | a i = 0}.Infinite)
    (h : InitAcc a α) : α ∈ rearrSums a := by
  obtain ⟨F, hFmono, hFr, hFa⟩ := exists_finset_chain h
  choose T hT hTc using exists_zero_block hz
  set V : ℕ → ℝ := fun k ↦ |α| + ∑ i ∈ F k, |a i| with hV
  have hV0 : ∀ j, 0 ≤ V j := fun j ↦ by
    simp only [hV]
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  set b : ℕ → ℕ → ℕ := fun k q ↦
    ⌈((k : ℝ) + 1) * (q * V k + (F (k + 1)).card * V (k + 1))⌉₊ + k + 1 with hb
  set l := chain F T b with hl
  have hnd : ∀ k, (l k).Nodup := nodup_chain hT
  have hcov : ∀ n, ∀ k < n, k ∈ l n := by
    intro n k hk
    cases n with
    | zero => omega
    | succ n => exact List.mem_toFinset.1 (subset_chain_succ n (hFr n (mem_range.2 hk)))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_of_prefix_chain l hnd prefix_chain hcov
  refine ⟨π, ?_⟩
  -- lengths of the stages
  set p : ℕ → ℕ := fun k ↦ (l k).length with hp
  set q : ℕ → ℕ := fun k ↦ (newPart F k (l k)).length with hq
  have hpq : ∀ k, p (k + 1) = q k + b k (q k) := fun k ↦ length_chain_succ hTc k
  have hqp : ∀ j, q j ≤ p (j + 1) := fun j ↦ by rw [hpq]; omega
  have hqF : ∀ j, q j ≤ p j + (F j).card := fun j ↦ length_newPart_le j (l j)
  -- partial sums
  set S : ℕ → ℝ := fun M ↦ ∑ n ∈ range (M + 1), a (π n) with hS
  have hSl : ∀ n M, M + 1 ≤ p n → S M = (((l n).take (M + 1)).map a).sum :=
    fun n M hM ↦ Equiv.Perm.sum_range_of_prefix_chain hπ a n hM
  have hmem : ∀ k, ∀ i ∈ l (k + 1), i ∈ F k ∨ a i = 0 := mem_chain_succ hFmono hT
  -- before the end of stage `k` the partial sums are bounded by `∑_{F k} |a|`
  have hP1 : ∀ k M, M < p (k + 1) → |S M - α| ≤ V k := by
    intro k M hM
    rw [hSl (k + 1) M hM]
    have hndt : ((l (k + 1)).take (M + 1)).Nodup := (hnd _).sublist (List.take_sublist _ _)
    have hsub : ((l (k + 1)).take (M + 1)).toFinset ⊆ (l (k + 1)).toFinset := fun i hi ↦
      List.mem_toFinset.2 (List.take_subset _ _ (List.mem_toFinset.1 hi))
    have h1 : |(((l (k + 1)).take (M + 1)).map a).sum| ≤ ∑ i ∈ F k, |a i| := by
      rw [← List.sum_toFinset a hndt]
      calc _ ≤ ∑ i ∈ ((l (k + 1)).take (M + 1)).toFinset, |a i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ (l (k + 1)).toFinset, |a i| :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
        _ = ∑ i ∈ F k, |a i| := by
            rw [List.sum_toFinset _ (hnd _)]
            refine sum_map_eq_of_subset (hnd _) _ (subset_chain_succ k) fun i hi ↦ ?_
            rcases hmem k i hi with h | h
            · exact Or.inl h
            · exact Or.inr (by simp [h])
    calc |(((l (k + 1)).take (M + 1)).map a).sum - α|
        ≤ |(((l (k + 1)).take (M + 1)).map a).sum| + |α| := abs_sub _ _
      _ ≤ V k := by simp only [hV]; linarith
  -- during the zero block of stage `k` the partial sums equal `∑_{F k} a`
  have hP2 : ∀ k M, q k ≤ M → M < p (k + 1) → |S M - α| < 1 / ((k : ℝ) + 1) := by
    intro k M hqM hM
    rw [hSl (k + 1) M hM]
    have hndt : ((l (k + 1)).take (M + 1)).Nodup := (hnd _).sublist (List.take_sublist _ _)
    have htake : (l (k + 1)).take (q k) = newPart F k (l k) := by
      rw [hl, chain_succ]
      exact List.take_left' rfl
    have hFsub : F k ⊆ ((l (k + 1)).take (M + 1)).toFinset := by
      intro i hi
      have h1 := subset_newPart (F := F) k (l k) hi
      rw [← htake, List.mem_toFinset] at h1
      rw [List.mem_toFinset]
      have h2 : (l (k + 1)).take (q k) = ((l (k + 1)).take (M + 1)).take (q k) := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [h2] at h1
      exact List.take_subset _ _ h1
    rw [sum_map_eq_of_subset hndt a hFsub fun i hi ↦ hmem k i (List.take_subset _ _ hi)]
    exact hFa k
  have hmono : Monotone p := monotone_nat_of_le_succ fun k ↦ (prefix_chain k).length_le
  have hpk : ∀ k, k ≤ p k := by
    intro k
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [hpq]
      simp only [hb]
      omega
  refine tendsto_mean_of_stages (S := S) hmono hpk fun k N hN1 hN2 ↦ ?_
  set c : ℝ := 1 / ((k : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ M ∈ range N, |S M - α| ≤
      c + ((if M < q k then V k else 0) +
        (if M ∈ Ico (p (k + 1)) (q (k + 1)) then V (k + 1) else 0)) := by
    intro M hM
    rw [mem_range] at hM
    by_cases h1 : M < q k
    · rw [if_pos h1]
      have := hP1 k M (lt_of_lt_of_le h1 (hqp k))
      split_ifs <;> linarith [hV0 (k + 1)]
    · rw [if_neg h1]
      by_cases h2 : M < p (k + 1)
      · have := hP2 k M (by omega) h2
        rw [if_neg (by rw [mem_Ico]; omega)]
        linarith
      · by_cases h3 : M < q (k + 1)
        · rw [if_pos (mem_Ico.2 ⟨by omega, h3⟩)]
          have := hP1 (k + 1) M (lt_of_lt_of_le h3 (hqp (k + 1)))
          linarith
        · rw [if_neg (by rw [mem_Ico]; omega)]
          have h4 := hP2 (k + 1) M (by omega) (hM.trans hN2)
          have h5 : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ c := by
            rw [hc]
            gcongr
            linarith
          linarith
  have hs1 : ∑ M ∈ range N, (if M < q k then V k else 0) ≤ q k * V k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hV0 k)
    have : ((range N).filter (· < q k)) ⊆ range (q k) := fun M hM ↦
      mem_range.2 (mem_filter.1 hM).2
    exact_mod_cast (card_le_card this).trans (card_range _).le
  have hs2 : ∑ M ∈ range N, (if M ∈ Ico (p (k + 1)) (q (k + 1)) then V (k + 1) else 0) ≤
      (F (k + 1)).card * V (k + 1) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hV0 (k + 1))
    have : ((range N).filter (· ∈ Ico (p (k + 1)) (q (k + 1)))) ⊆ Ico (p (k + 1)) (q (k + 1)) :=
      fun M hM ↦ (mem_filter.1 hM).2
    have h1 := (card_le_card this).trans (Nat.card_Ico _ _).le
    have h2 := hqF (k + 1)
    exact_mod_cast h1.trans (by omega)
  have hblock : ((k : ℝ) + 1) * (q k * V k + (F (k + 1)).card * V (k + 1)) ≤ N := by
    have h1 := Nat.le_ceil (((k : ℝ) + 1) * (q k * V k + (F (k + 1)).card * V (k + 1)))
    have h2 : b k (q k) ≤ N := by have := hpq k; omega
    have h3 : (⌈((k : ℝ) + 1) * (q k * V k + (F (k + 1)).card * V (k + 1))⌉₊ : ℝ) ≤ N := by
      exact_mod_cast (show ⌈((k : ℝ) + 1) * (q k * V k + (F (k + 1)).card * V (k + 1))⌉₊ ≤ N by
        simp only [hb] at h2; omega)
    linarith
  have hsmall : q k * V k + (F (k + 1)).card * V (k + 1) ≤ c * N := by
    rw [hc, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hblock
  calc ∑ M ∈ range N, |S M - α|
      ≤ ∑ M ∈ range N, (c + ((if M < q k then V k else 0) +
          (if M ∈ Ico (p (k + 1)) (q (k + 1)) then V (k + 1) else 0))) := sum_le_sum hpt
    _ = N * c + (∑ M ∈ range N, (if M < q k then V k else 0) +
          ∑ M ∈ range N, (if M ∈ Ico (p (k + 1)) (q (k + 1)) then V (k + 1) else 0)) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ N * c + c * N := by linarith
    _ = 2 / ((k : ℝ) + 1) * N := by rw [hc]; ring

end Funktor.P28
