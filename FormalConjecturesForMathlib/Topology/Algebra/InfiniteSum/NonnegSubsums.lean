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

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite subsums of nonnegative families

Facts about finite subsums used when building rearrangements of series by hand.

## Main statements

* `summable_ite_mem_finset_zero_iff`: setting a family to zero on a finite set of indices does not
  change its summability.
* `exists_lt_sum_of_not_summable`: a non-summable family of nonnegative reals has finite subsums
  exceeding any bound.
* `exists_disjoint_sum_gt_of_not_summable`: a non-summable family of nonnegative reals has, away
  from any finite set of indices, finite subsums exceeding any bound.
* `Finset.exists_subset_sum_mem_Ico`: finitely many terms in `(0, ε)` with sum at least `t ≥ 0`
  contain a subfamily whose sum lies in `[t, t + ε)`.
-/

@[expose] public section

open Finset

/-- Setting a family to zero on a finite set of indices does not change its summability. -/
theorem summable_ite_mem_finset_zero_iff {ι α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {f : ι → α} (E : Finset ι) [DecidablePred (· ∈ E)] :
    Summable (fun i ↦ if i ∈ E then 0 else f i) ↔ Summable f := by
  refine summable_congr_cofinite ?_
  filter_upwards [E.finite_toSet.compl_mem_cofinite] with i hi
  exact if_neg hi

/-- A non-summable family of nonnegative reals has finite subsums exceeding any bound. -/
theorem exists_lt_sum_of_not_summable {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hns : ¬ Summable f) (C : ℝ) : ∃ s : Finset ι, C < ∑ i ∈ s, f i := by
  by_contra hcon
  push Not at hcon
  exact hns (summable_of_sum_le hf hcon)

/-- A non-summable family of nonnegative reals has, away from any finite set of indices, finite
subsums exceeding any bound. -/
theorem exists_disjoint_sum_gt_of_not_summable {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hns : ¬ Summable f) (E : Finset ι) (C : ℝ) :
    ∃ G : Finset ι, Disjoint E G ∧ C < ∑ i ∈ G, f i := by
  classical
  obtain ⟨s, hs⟩ := exists_lt_sum_of_not_summable (f := fun i ↦ if i ∈ E then 0 else f i)
    (fun i ↦ by split_ifs; exacts [le_rfl, hf i]) (mt (summable_ite_mem_finset_zero_iff E).1 hns) C
  refine ⟨s.filter (· ∉ E), disjoint_left.2 fun i hiE hiG ↦ (mem_filter.1 hiG).2 hiE, ?_⟩
  simpa only [sum_filter, ite_not] using hs

/-- Finitely many terms in `(0, ε)` with sum at least `t ≥ 0` contain a subfamily whose sum lies
in `[t, t + ε)`. -/
theorem Finset.exists_subset_sum_mem_Ico {ι M : Type*} [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] {f : ι → M} {ε t : M} (hε : 0 < ε) (ht : 0 ≤ t) (G : Finset ι)
    (hpos : ∀ i ∈ G, 0 < f i ∧ f i < ε) (hG : t ≤ ∑ i ∈ G, f i) :
    ∃ G' ⊆ G, t ≤ ∑ i ∈ G', f i ∧ ∑ i ∈ G', f i < t + ε := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, hG, ?_⟩
    rw [sum_empty]
    exact add_pos_of_nonneg_of_pos ht hε
  | insert x s hx ih =>
    by_cases hlt : ∑ i ∈ insert x s, f i < t + ε
    · exact ⟨insert x s, subset_refl _, hG, hlt⟩
    · rw [sum_insert hx, not_lt] at hlt
      have hfx := hpos x (mem_insert_self x s)
      have h3 : ε + t < ε + ∑ i ∈ s, f i := by
        rw [add_comm ε t]
        exact hlt.trans_lt (add_lt_add_left hfx.2 _)
      obtain ⟨G', hG's, h1, h2⟩ :=
        ih (fun i hi ↦ hpos i (mem_insert_of_mem hi)) (lt_of_add_lt_add_left h3).le
      exact ⟨G', hG's.trans (subset_insert x s), h1, h2⟩
