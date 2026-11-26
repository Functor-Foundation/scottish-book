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
import FormalConjectures.ScottishBook.«133»

/-!
# Scottish Book Problem 133: the separable case

Proof of `ScottishBook133.scottish_book_133.variants.separable`: take a countable subcover
`c₀, c₁, …` of the clopen cover and make it disjoint, `dₖ = cₖ \ (c₀ ∪ ⋯ ∪ cₖ₋₁)`; the sets `dₖ`
are clopen, pairwise disjoint, cover the space and refine the cover.
-/

open ScottishBook133

namespace Funktor.ScottishBook133

open Set TopologicalSpace

/-- Scottish Book Problem 133, separable case. -/
theorem scottish_book_133_separable (X : Type) [MetricSpace X] [SeparableSpace X]
    (𝒰 : Set (Set X)) (h𝒰 : ∀ U ∈ 𝒰, IsClopen U) (hcov : ⋃₀ 𝒰 = univ) :
    ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsClopen V) ∧ ⋃₀ 𝒱 = univ ∧ 𝒱.PairwiseDisjoint id ∧
      Refines 𝒱 𝒰 := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨∅, fun V hV ↦ absurd hV (notMem_empty V), ?_, pairwiseDisjoint_empty,
      fun V hV ↦ absurd hV (notMem_empty V)⟩
    exact eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim
  obtain ⟨T, hTc, hTsub, hTU⟩ := isOpen_sUnion_countable 𝒰 (fun U hU ↦ (h𝒰 U hU).isOpen)
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sUnion_empty, hcov] at hTU
    exact univ_nonempty.ne_empty hTU.symm
  obtain ⟨c, hc⟩ := hTc.exists_eq_range hTne
  have hcU : ∀ k, c k ∈ 𝒰 := fun k ↦ hTsub (hc ▸ mem_range_self k)
  have hcov' : ∀ x, ∃ k, x ∈ c k := by
    intro x
    have : x ∈ ⋃₀ T := by rw [hTU, hcov]; trivial
    obtain ⟨C, hC, hxC⟩ := this
    rw [hc] at hC
    obtain ⟨k, rfl⟩ := hC
    exact ⟨k, hxC⟩
  let d : ℕ → Set X := fun k ↦ c k \ ⋃ j ∈ Finset.range k, c j
  have hdclopen : ∀ k, IsClopen (d k) := fun k ↦
    (h𝒰 _ (hcU k)).diff (isClopen_biUnion_finset fun j _ ↦ h𝒰 _ (hcU j))
  have hdU : ∀ x, ∃ k, x ∈ d k := by
    intro x
    refine ⟨Nat.find (hcov' x), Nat.find_spec (hcov' x), ?_⟩
    simp only [mem_iUnion, Finset.mem_range, not_exists]
    exact fun j hj ↦ Nat.find_min (hcov' x) hj
  have hddisj : ∀ k l, k ≠ l → Disjoint (d k) (d l) := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact disjoint_left.2 fun x hxk hxl ↦ hxl.2 (mem_biUnion (Finset.mem_range.2 h) hxk.1)
    · exact disjoint_left.2 fun x hxk hxl ↦ hxk.2 (mem_biUnion (Finset.mem_range.2 h) hxl.1)
  refine ⟨range d, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact hdclopen k
  · exact eq_univ_of_forall fun x ↦ (hdU x).elim fun k hk ↦ ⟨d k, mem_range_self k, hk⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne
    exact hddisj k l fun h ↦ hne (by rw [h])
  · rintro _ ⟨k, rfl⟩
    exact ⟨c k, hcU k, sdiff_subset⟩

end Funktor.ScottishBook133
