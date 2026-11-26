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
public import Mathlib.Order.Disjointed

/-!
# Countably additive functions on complete Boolean algebras

* `Order.CountableChainCondition α`: every family of pairwise disjoint elements of `α` is
  countable (the countable chain condition, *ccc*).
* `Order.WeaklyDistributive α`: von Neumann's weak distributive law: if `a i 0 ≤ a i 1 ≤ ⋯` for
  every `i`, then `⨅ i, ⨆ k, a i k = ⨆ φ, ⨅ i, a i (φ i)`.
* `IsCountablyAdditive μ`: a real function `μ` on a complete Boolean algebra vanishes at `⊥` and is
  countably additive on sequences of pairwise disjoint elements.

Main results:
* `IsCountablyAdditive.map_sup_of_disjoint`, `IsCountablyAdditive.tendsto_iSup_of_monotone`
  (continuity from below), `IsCountablyAdditive.mono`, `IsCountablyAdditive.le_tsum_of_iSup`
  (countable subadditivity) for nonnegative `μ`;
* `IsCountablyAdditive.countableChainCondition`, `IsCountablyAdditive.weaklyDistributive`
  (J. von Neumann, 1937): a complete Boolean algebra carrying a strictly positive countably
  additive real function satisfies the countable chain condition and the weak distributive law.
  The former rests on `IsCountablyAdditive.card_mul_le_of_pairwiseDisjoint` and
  `IsCountablyAdditive.finite_setOf_lt_of_pairwiseDisjoint` (a disjoint family has only finitely
  many members of measure above `δ > 0`).
  The latter is assembled from `IsCountablyAdditive.tendsto_sdiff_of_monotone`,
  `IsCountablyAdditive.exists_map_sdiff_iInf_le` and `IsCountablyAdditive.eq_bot_of_forall_pos_le`.
  Von Neumann asked whether the converse holds (Problem 163 of the Scottish Book). It does not:
  answering Maharam's problem, Talagrand (2008) constructed an exhaustive submeasure that is not
  equivalent to a measure, and the associated complete Boolean algebra satisfies both conditions
  but carries no strictly positive countably additive function.

Used for Problem 163 of the Scottish Book.

## References

* D. Maharam, *An algebraic characterization of measure algebras*, Ann. of Math. 48 (1947),
  154–167.
* M. Talagrand, *Maharam's problem*, Ann. of Math. 168 (2008), 981–1009.
-/

@[expose] public section

open Filter Function Topology

variable {α : Type*}

namespace Order

variable (α) in
/-- The countable chain condition: every family of pairwise disjoint elements is countable. -/
def CountableChainCondition [PartialOrder α] [OrderBot α] : Prop :=
  ∀ s : Set α, s.PairwiseDisjoint id → s.Countable

variable (α) in
/-- Von Neumann's weak distributive law: for every double sequence `a` which is monotone in the
second index, `⨅ i, ⨆ k, a i k = ⨆ φ, ⨅ i, a i (φ i)`. -/
def WeaklyDistributive [CompleteLattice α] : Prop :=
  ∀ a : ℕ → ℕ → α, (∀ i, Monotone (a i)) → ⨅ i, ⨆ k, a i k = ⨆ φ : ℕ → ℕ, ⨅ i, a i (φ i)

/-- The inequality `⨆ φ, ⨅ i, a i (φ i) ≤ ⨅ i, ⨆ k, a i k` holds in every complete lattice. -/
theorem iSup_iInf_comp_le_iInf_iSup [CompleteLattice α] (a : ℕ → ℕ → α) :
    ⨆ φ : ℕ → ℕ, ⨅ i, a i (φ i) ≤ ⨅ i, ⨆ k, a i k :=
  iSup_le fun φ ↦ le_iInf fun i ↦ (iInf_le (fun i ↦ a i (φ i)) i).trans (le_iSup (a i) (φ i))

end Order

/-- A real function on a complete Boolean algebra which vanishes at `⊥` and is countably additive on
sequences of pairwise disjoint elements. -/
structure IsCountablyAdditive [CompleteBooleanAlgebra α] (μ : α → ℝ) : Prop where
  map_bot : μ ⊥ = 0
  hasSum_iSup : ∀ ⦃a : ℕ → α⦄, Pairwise (Disjoint on a) →
    HasSum (fun i ↦ μ (a i)) (μ (⨆ i, a i))

namespace IsCountablyAdditive

variable [CompleteBooleanAlgebra α] {μ : α → ℝ}

theorem map_sup_of_disjoint (hμ : IsCountablyAdditive μ) {x y : α} (h : Disjoint x y) :
    μ (x ⊔ y) = μ x + μ y := by
  classical
  let d : ℕ → α := fun i ↦ if i = 0 then x else if i = 1 then y else ⊥
  have hd : Pairwise (Disjoint on d) := by
    intro i j hij
    simp only [Function.onFun, d]
    split_ifs <;> simp_all [h.symm]
  have hsup : ⨆ i, d i = x ⊔ y := by
    apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      simp only [d]
      split_ifs
      · exact le_sup_left
      · exact le_sup_right
      · exact bot_le
    · exact sup_le (le_iSup_of_le 0 (by simp [d])) (le_iSup_of_le 1 (by simp [d]))
  have h1 := hμ.hasSum_iSup hd
  rw [hsup] at h1
  have h2 : HasSum (fun i ↦ μ (d i)) (μ x + μ y) := by
    have : HasSum (fun i ↦ μ (d i)) (∑ i ∈ Finset.range 2, μ (d i)) :=
      hasSum_sum_of_ne_finset_zero (fun i hi ↦ by
        simp only [Finset.mem_range, not_lt] at hi
        simp [d, show i ≠ 0 by omega, show i ≠ 1 by omega, hμ.map_bot])
    simpa [Finset.sum_range_succ, d] using this
  exact h1.unique h2

theorem hasSum_disjointed (hμ : IsCountablyAdditive μ) (e : ℕ → α) :
    HasSum (fun i ↦ μ (disjointed e i)) (μ (⨆ i, e i)) := by
  have := hμ.hasSum_iSup (disjoint_disjointed e)
  rwa [iSup_disjointed] at this

theorem eq_sum_disjointed_of_monotone (hμ : IsCountablyAdditive μ) {s : ℕ → α} (hs : Monotone s)
    (n : ℕ) : μ (s n) = ∑ i ∈ Finset.range (n + 1), μ (disjointed s i) := by
  induction n with
  | zero => simp [disjointed_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := hs.disjointed_succ_sup n
    rw [Order.succ_eq_add_one] at h
    conv_lhs => rw [← h]
    rw [hμ.map_sup_of_disjoint, add_comm]
    rw [disjointed_apply]
    exact disjoint_sdiff_self_left.mono_right (Finset.le_sup (f := s) (by simp))

/-- Continuity from below. -/
theorem tendsto_iSup_of_monotone (hμ : IsCountablyAdditive μ) {s : ℕ → α} (hs : Monotone s) :
    Tendsto (fun n ↦ μ (s n)) atTop (𝓝 (μ (⨆ i, s i))) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (hμ.hasSum_disjointed s).tendsto_sum_nat
  exact h.congr fun n ↦ (hμ.eq_sum_disjointed_of_monotone hs n).symm

theorem map_sdiff (hμ : IsCountablyAdditive μ) (x y : α) : μ (x \ y) = μ x - μ (x ⊓ y) := by
  have := hμ.map_sup_of_disjoint (disjoint_inf_sdiff (x := x) (y := y))
  rw [sup_inf_sdiff] at this
  linarith

theorem mono (hμ : IsCountablyAdditive μ) (h0 : ∀ a, 0 ≤ μ a) {a b : α} (hab : a ≤ b) :
    μ a ≤ μ b := by
  have := hμ.map_sup_of_disjoint (disjoint_sdiff_self_right (x := a) (y := b))
  rw [sup_sdiff_cancel_right hab] at this
  linarith [h0 (b \ a)]

/-- Countable subadditivity. -/
theorem le_tsum_of_iSup (hμ : IsCountablyAdditive μ) (h0 : ∀ a, 0 ≤ μ a) (e : ℕ → α)
    (he : Summable fun i ↦ μ (e i)) : μ (⨆ i, e i) ≤ ∑' i, μ (e i) :=
  hasSum_le (fun i ↦ hμ.mono h0 (disjointed_le e i)) (hμ.hasSum_disjointed e) he.hasSum

theorem map_finsetSup_of_pairwiseDisjoint (hμ : IsCountablyAdditive μ) {s : Set α}
    (hs : s.PairwiseDisjoint id) (F : Finset α) (hF : (F : Set α) ⊆ s) :
    μ (F.sup id) = ∑ a ∈ F, μ a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hμ.map_bot]
  | insert x F hx ih =>
    have hF' : (F : Set α) ⊆ s := fun b hb ↦ hF (by simp [Finset.mem_coe.1 hb])
    rw [Finset.sup_insert, Finset.sum_insert hx, id, hμ.map_sup_of_disjoint, ih hF']
    rw [Finset.disjoint_sup_right]
    intro b hb
    exact hs (hF (by simp)) (hF (by simp [hb])) (by rintro rfl; exact hx hb)

/-- A strictly positive countably additive function is nonnegative. -/
theorem nonneg_of_pos (hμ : IsCountablyAdditive μ) (hpos : ∀ a, a ≠ ⊥ → 0 < μ a) (a : α) :
    0 ≤ μ a := by
  rcases eq_or_ne a ⊥ with rfl | h
  · rw [hμ.map_bot]
  · exact (hpos a h).le

/-- For nonnegative `μ`, a finite subfamily `F` of a pairwise disjoint family on which `μ ≥ δ`
satisfies `#F · δ ≤ μ ⊤`. -/
theorem card_mul_le_of_pairwiseDisjoint (hμ : IsCountablyAdditive μ) (h0 : ∀ a, 0 ≤ μ a)
    {s : Set α} (hs : s.PairwiseDisjoint id) {F : Finset α} (hF : (F : Set α) ⊆ s) {δ : ℝ}
    (hδ : ∀ a ∈ F, δ ≤ μ a) : (F.card : ℝ) * δ ≤ μ ⊤ :=
  calc (F.card : ℝ) * δ = F.card • δ := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ a ∈ F, μ a := Finset.card_nsmul_le_sum F _ _ hδ
    _ = μ (F.sup id) := (hμ.map_finsetSup_of_pairwiseDisjoint hs F hF).symm
    _ ≤ μ ⊤ := hμ.mono h0 le_top

/-- For nonnegative `μ` and `δ > 0`, a pairwise disjoint family has only finitely many members
`a` with `δ < μ a`. -/
theorem finite_setOf_lt_of_pairwiseDisjoint (hμ : IsCountablyAdditive μ) (h0 : ∀ a, 0 ≤ μ a)
    {s : Set α} (hs : s.PairwiseDisjoint id) {δ : ℝ} (hδ : 0 < δ) :
    {a ∈ s | δ < μ a}.Finite := by
  by_contra hinf
  obtain ⟨F, hFsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈μ ⊤ / δ⌉₊ + 1)
  have h := hμ.card_mul_le_of_pairwiseDisjoint h0 hs (fun a ha ↦ (hFsub ha).1)
    fun a ha ↦ (hFsub ha).2.le
  have hceil : μ ⊤ / δ < ((⌈μ ⊤ / δ⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (μ ⊤ / δ)]
  rw [div_lt_iff₀ hδ, ← hcard] at hceil
  linarith

/-- A complete Boolean algebra carrying a strictly positive countably additive real function
satisfies the countable chain condition. -/
theorem countableChainCondition (hμ : IsCountablyAdditive μ) (hpos : ∀ a, a ≠ ⊥ → 0 < μ a) :
    Order.CountableChainCondition α := by
  intro S hS
  have hfin (n : ℕ) : {a ∈ S | 1 / ((n : ℝ) + 1) < μ a}.Finite :=
    hμ.finite_setOf_lt_of_pairwiseDisjoint (hμ.nonneg_of_pos hpos) hS Nat.one_div_pos_of_nat
  have hsub : S ⊆ {⊥} ∪ ⋃ n : ℕ, {a ∈ S | 1 / ((n : ℝ) + 1) < μ a} := by
    intro a ha
    by_cases h : a = ⊥
    · exact Or.inl h
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos a h)
      exact Or.inr (Set.mem_iUnion.2 ⟨n, ha, hn⟩)
  exact ((Set.countable_singleton ⊥).union
    (Set.countable_iUnion fun n ↦ (hfin n).countable)).mono hsub

/- ### Approximation lemmas for the weak distributive law -/

/-- If `s` is monotone and `c ≤ ⨆ k, s k`, then `μ (c \ s k) → 0`. -/
theorem tendsto_sdiff_of_monotone (hμ : IsCountablyAdditive μ) {s : ℕ → α} (hs : Monotone s)
    {c : α} (hc : c ≤ ⨆ k, s k) : Tendsto (fun k ↦ μ (c \ s k)) atTop (𝓝 0) := by
  have hmono : Monotone fun k ↦ c ⊓ s k := fun k l hkl ↦ inf_le_inf_left _ (hs hkl)
  have ht := hμ.tendsto_iSup_of_monotone hmono
  rw [← inf_iSup_eq, inf_eq_left.2 hc] at ht
  have := (tendsto_const_nhds (x := μ c)).sub ht
  rw [sub_self] at this
  exact this.congr fun k ↦ (hμ.map_sdiff c (s k)).symm

/-- If `μ (c \ s i k) → 0` as `k → ∞` for every `i`, then for every `ε > 0` there is a choice
`φ` of indices with `μ (c \ ⨅ i, s i (φ i)) ≤ ε`. -/
theorem exists_map_sdiff_iInf_le (hμ : IsCountablyAdditive μ) (h0 : ∀ a, 0 ≤ μ a) {c : α}
    {s : ℕ → ℕ → α} (hs : ∀ i, Tendsto (fun k ↦ μ (c \ s i k)) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : ℕ → ℕ, μ (c \ ⨅ i, s i (φ i)) ≤ ε := by
  have hφ : ∀ i, ∃ k, μ (c \ s i k) < ε / 2 / 2 ^ i := fun i ↦
    ((hs i).eventually (gt_mem_nhds (by positivity))).exists
  choose φ hφ using hφ
  refine ⟨φ, ?_⟩
  have hsum : Summable fun i ↦ μ (c \ s i (φ i)) :=
    Summable.of_nonneg_of_le (fun i ↦ h0 _) (fun i ↦ (hφ i).le) (summable_geometric_two' ε)
  calc μ (c \ ⨅ i, s i (φ i)) = μ (⨆ i, c \ s i (φ i)) := by rw [sdiff_iInf_eq]
    _ ≤ ∑' i, μ (c \ s i (φ i)) := hμ.le_tsum_of_iSup h0 _ hsum
    _ ≤ ∑' i, ε / 2 / 2 ^ i := hsum.tsum_le_tsum (fun i ↦ (hφ i).le) (summable_geometric_two' ε)
    _ = ε := tsum_geometric_two' ε

/-- For a strictly positive `μ`, an element `x` with `μ x ≤ ε` for every `ε > 0` is `⊥`. -/
theorem eq_bot_of_forall_pos_le (hpos : ∀ a, a ≠ ⊥ → 0 < μ a) {x : α}
    (hx : ∀ ε > 0, μ x ≤ ε) : x = ⊥ := by
  by_contra h
  have := hpos _ h
  linarith [hx (μ x / 2) (by linarith)]

/- ### Von Neumann's theorem -/

/-- A complete Boolean algebra carrying a strictly positive countably additive real function
satisfies von Neumann's weak distributive law. -/
theorem weaklyDistributive (hμ : IsCountablyAdditive μ) (hpos : ∀ a, a ≠ ⊥ → 0 < μ a) :
    Order.WeaklyDistributive α := by
  have h0 := hμ.nonneg_of_pos hpos
  intro a ha
  refine le_antisymm ?_ (Order.iSup_iInf_comp_le_iInf_iSup a)
  refine sdiff_eq_bot_iff.1 (eq_bot_of_forall_pos_le hpos fun ε hε ↦ ?_)
  obtain ⟨φ, hφ⟩ := hμ.exists_map_sdiff_iInf_le h0
    (fun i ↦ hμ.tendsto_sdiff_of_monotone (ha i) (iInf_le _ i)) hε
  exact (hμ.mono h0 (sdiff_le_sdiff_left (le_iSup (fun φ : ℕ → ℕ ↦ ⨅ i, a i (φ i)) φ))).trans hφ

end IsCountablyAdditive
