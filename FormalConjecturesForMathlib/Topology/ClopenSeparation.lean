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

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Logic.Encodable.Basic

/-!
# Separating closed sets by clopen sets

A space is `ClopenSeparated` if any two disjoint closed sets are separated by a clopen set (for
normal spaces: large inductive dimension `Ind X ≤ 0`). Small inductive dimension zero (a base of
clopen sets) does not imply it even for complete metric spaces (Roy 1968, Kulesza 1990), but it
does under countability assumptions, and the two conditions of Scottish Book problems 127 and 133
(countable intersections of clopen sets, disjoint clopen refinements) imply it.

## Main results

* `exists_isClopen_of_countable_cover`: a countable clopen cover whose members each miss `F` or
  miss `G` yields a clopen set containing `F` and missing `G`, and its version
  `exists_isClopen_of_encodable_cover` for encodable index types. The first-index function is
  locally constant (`isLocallyConstant_nat_find_of_isClopen`, via its fibers
  `Set.preimage_nat_find_singleton`), and `IsLocallyConstant.exists_isClopen_of_mem` turns a
  locally constant choice of cover members into a separating clopen set.
* `ClopenSeparated.of_lindelofSpace`: a Lindelöf space with a base of clopen sets.
* `ClopenSeparated.of_countable_inter`: every closed set is a countable intersection of clopen sets,
  via `Disjoint.exists_mem_sum_elim_compl` (the complements of two families with disjoint
  intersections cover the space).
* `ClopenSeparated.of_disjoint_refinement`: every clopen cover has a disjoint clopen refinement,
  via `IsTopologicalBasis.exists_isClopen_mem_disjoint_or_disjoint` (clopen sets around points
  missing `F` or `G`), `isClopen_sUnion_of_pairwiseDisjoint` (a union of members of a disjoint
  open cover is clopen) and `exists_isClopen_of_pairwiseDisjoint_cover`.
-/

@[expose] public section

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Disjoint closed sets of `X` are separated by clopen sets (large inductive dimension `≤ 0`,
for normal `X`). -/
def ClopenSeparated (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F G : Set X, IsClosed F → IsClosed G → Disjoint F G →
    ∃ U, IsClopen U ∧ F ⊆ U ∧ Disjoint U G

/- ### The first-index function of a countable cover -/

/-- The fiber over `n` of the first-index function of a countable cover `c` is `c n` minus the
earlier members of the cover. -/
theorem Set.preimage_nat_find_singleton {α : Type*} (c : ℕ → Set α)
    [∀ x n, Decidable (x ∈ c n)] (hcov : ∀ x, ∃ n, x ∈ c n) (n : ℕ) :
    (fun x ↦ Nat.find (hcov x)) ⁻¹' {n} = c n \ ⋃ j ∈ Finset.range n, c j := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_iUnion, Finset.mem_range,
    exists_prop, not_exists, not_and]
  rw [Nat.find_eq_iff]

/-- The first-index function of a countable clopen cover is locally constant. -/
theorem isLocallyConstant_nat_find_of_isClopen (c : ℕ → Set X) [∀ x n, Decidable (x ∈ c n)]
    (hc : ∀ n, IsClopen (c n)) (hcov : ∀ x, ∃ n, x ∈ c n) :
    IsLocallyConstant fun x ↦ Nat.find (hcov x) := by
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun n ↦ ?_
  rw [Set.preimage_nat_find_singleton]
  exact (hc n).isOpen.sdiff (isClosed_biUnion_finset fun j _ ↦ (hc j).isClosed)

/-- If a locally constant function `k` picks for every point `x` a member `c (k x)` of a cover
containing `x`, and each member misses `F` or misses `G`, then some clopen set contains `F` and
misses `G`. -/
theorem IsLocallyConstant.exists_isClopen_of_mem {ι : Type*} {k : X → ι}
    (hk : IsLocallyConstant k) (c : ι → Set X) (hmem : ∀ x, x ∈ c (k x)) {F G : Set X}
    (hmiss : ∀ i, Disjoint (c i) F ∨ Disjoint (c i) G) :
    ∃ U, IsClopen U ∧ F ⊆ U ∧ Disjoint U G := by
  refine ⟨k ⁻¹' {i | Disjoint (c i) G}, ⟨?_, hk _⟩, fun x hx ↦ ?_, ?_⟩
  · rw [← isOpen_compl_iff, ← preimage_compl]
    exact hk _
  · exact (hmiss (k x)).resolve_left fun h ↦ Set.disjoint_left.1 h (hmem x) hx
  · exact Set.disjoint_left.2 fun x hx hxG ↦ Set.disjoint_left.1 hx (hmem x) hxG

/- ### Countable clopen covers -/

/-- A countable clopen cover whose members each miss `F` or miss `G` gives a clopen set
containing `F` and missing `G`. -/
theorem exists_isClopen_of_countable_cover (c : ℕ → Set X) (hc : ∀ n, IsClopen (c n))
    (hcov : ∀ x, ∃ n, x ∈ c n) {F G : Set X}
    (hmiss : ∀ n, Disjoint (c n) F ∨ Disjoint (c n) G) :
    ∃ U, IsClopen U ∧ F ⊆ U ∧ Disjoint U G := by
  classical
  exact (isLocallyConstant_nat_find_of_isClopen c hc hcov).exists_isClopen_of_mem c
    (fun x ↦ Nat.find_spec (hcov x)) hmiss

/-- In a Lindelöf space with a base of clopen sets, disjoint closed sets are separated by a
clopen set. -/
theorem exists_isClopen_of_lindelofSpace [LindelofSpace X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) {F G : Set X} (hF : IsClosed F)
    (hG : IsClosed G) (hFG : Disjoint F G) : ∃ U, IsClopen U ∧ F ⊆ U ∧ Disjoint U G := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, isClopen_empty, fun x _ ↦ (IsEmpty.false x).elim, empty_disjoint _⟩
  have hC : ∀ x : X, ∃ C, IsClopen C ∧ x ∈ C ∧ (Disjoint C F ∨ Disjoint C G) := by
    intro x
    by_cases hx : x ∈ F
    · have hxG : x ∈ Gᶜ := fun h ↦ hFG.ne_of_mem hx h rfl
      obtain ⟨C, hC, hxC, hCG⟩ := hb.exists_subset_of_mem_open hxG hG.isOpen_compl
      exact ⟨C, hC, hxC, Or.inr (subset_compl_iff_disjoint_right.1 hCG)⟩
    · obtain ⟨C, hC, hxC, hCF⟩ := hb.exists_subset_of_mem_open hx hF.isOpen_compl
      exact ⟨C, hC, hxC, Or.inl (subset_compl_iff_disjoint_right.1 hCF)⟩
  choose C hCc hxC hCm using hC
  obtain ⟨r, hrc, hr⟩ := isLindelof_univ.elim_countable_subcover C (fun x ↦ (hCc x).isOpen)
    fun x _ ↦ mem_iUnion.2 ⟨x, hxC x⟩
  have hrne : r.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hr (mem_univ x))
    exact ⟨i, hi⟩
  obtain ⟨f, rfl⟩ := hrc.exists_eq_range hrne
  refine exists_isClopen_of_countable_cover (fun n ↦ C (f n)) (fun n ↦ hCc _) (fun x ↦ ?_)
    fun n ↦ hCm _
  obtain ⟨_, ⟨n, rfl⟩, hx⟩ := mem_iUnion₂.1 (hr (mem_univ x))
  exact ⟨n, hx⟩

/-- A Lindelöf space with a base of clopen sets is `ClopenSeparated`. -/
theorem ClopenSeparated.of_lindelofSpace [LindelofSpace X]
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) : ClopenSeparated X :=
  fun _ _ hF hG hFG ↦ exists_isClopen_of_lindelofSpace hb hF hG hFG

/-- A countable clopen cover, indexed by an encodable type, whose members each miss `F` or miss
`G` gives a clopen set containing `F` and missing `G`. -/
theorem exists_isClopen_of_encodable_cover {ι : Type*} [Encodable ι] (c : ι → Set X)
    (hc : ∀ i, IsClopen (c i)) (hcov : ∀ x, ∃ i, x ∈ c i) {F G : Set X}
    (hmiss : ∀ i, Disjoint (c i) F ∨ Disjoint (c i) G) :
    ∃ U, IsClopen U ∧ F ⊆ U ∧ Disjoint U G := by
  refine exists_isClopen_of_countable_cover (fun n ↦ (Encodable.decode (α := ι) n).elim ∅ c)
    (fun n ↦ ?_) (fun x ↦ ?_) fun n ↦ ?_
  · cases Encodable.decode (α := ι) n
    exacts [isClopen_empty, hc _]
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨Encodable.encode i, by simpa [Encodable.encodek] using hi⟩
  · cases Encodable.decode (α := ι) n
    exacts [Or.inl (empty_disjoint _), hmiss _]

/-- If the intersections of two families of sets are disjoint, the complements of all members of
both families cover the whole type. -/
theorem Disjoint.exists_mem_sum_elim_compl {α ι κ : Type*} {A : ι → Set α} {B : κ → Set α}
    (h : Disjoint (⋂ i, A i) (⋂ j, B j)) (x : α) :
    ∃ k, x ∈ Sum.elim (fun i ↦ (A i)ᶜ) (fun j ↦ (B j)ᶜ) k := by
  by_contra hx
  simp only [not_exists, Sum.forall, Sum.elim_inl, Sum.elim_inr, mem_compl_iff,
    not_not] at hx
  exact h.ne_of_mem (mem_iInter.2 hx.1) (mem_iInter.2 hx.2) rfl

/-- If every closed set is the intersection of a sequence of clopen sets, disjoint closed sets
are separated by clopen sets. -/
theorem ClopenSeparated.of_countable_inter
    (h : ∀ F : Set X, IsClosed F → ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ F = ⋂ n, U n) :
    ClopenSeparated X := by
  intro F G hF hG hFG
  obtain ⟨UF, hUF, rfl⟩ := h F hF
  obtain ⟨UG, hUG, rfl⟩ := h G hG
  -- the cover by the complements, indexed by `ℕ ⊕ ℕ`
  refine exists_isClopen_of_encodable_cover (Sum.elim (fun n ↦ (UF n)ᶜ) fun n ↦ (UG n)ᶜ)
    (Sum.rec (fun n ↦ (hUF n).compl) fun n ↦ (hUG n).compl) hFG.exists_mem_sum_elim_compl
    (Sum.rec (fun n ↦ Or.inl ?_) fun n ↦ Or.inr ?_)
  exacts [disjoint_compl_left_iff_subset.2 (iInter_subset _ n),
    disjoint_compl_left_iff_subset.2 (iInter_subset _ n)]

/-- In a space with a base of clopen sets, every point lies in a clopen set that misses one of two
disjoint closed sets. -/
theorem TopologicalSpace.IsTopologicalBasis.exists_isClopen_mem_disjoint_or_disjoint
    (hb : IsTopologicalBasis {s : Set X | IsClopen s}) {F G : Set X} (hF : IsClosed F)
    (hG : IsClosed G) (hFG : Disjoint F G) (x : X) :
    ∃ C, IsClopen C ∧ x ∈ C ∧ (Disjoint C F ∨ Disjoint C G) := by
  by_cases hx : x ∈ F
  · obtain ⟨C, hC, hxC, hCG⟩ :=
      hb.exists_subset_of_mem_open (hFG.notMem_of_mem_left hx) hG.isOpen_compl
    exact ⟨C, hC, hxC, Or.inr (subset_compl_iff_disjoint_right.1 hCG)⟩
  · obtain ⟨C, hC, hxC, hCF⟩ := hb.exists_subset_of_mem_open hx hF.isOpen_compl
    exact ⟨C, hC, hxC, Or.inl (subset_compl_iff_disjoint_right.1 hCF)⟩

/-- The union of any subfamily of a cover of `X` by pairwise disjoint open sets is clopen. -/
theorem isClopen_sUnion_of_pairwiseDisjoint {𝒱 𝒲 : Set (Set X)} (h𝒱 : ∀ V ∈ 𝒱, IsOpen V)
    (hcov : ⋃₀ 𝒱 = univ) (hdisj : 𝒱.PairwiseDisjoint id) (h𝒲 : 𝒲 ⊆ 𝒱) :
    IsClopen (⋃₀ 𝒲) := by
  refine ⟨?_, isOpen_sUnion fun V hV ↦ h𝒱 V (h𝒲 hV)⟩
  have hc : (⋃₀ 𝒲)ᶜ = ⋃₀ (𝒱 \ 𝒲) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun ⟨V, ⟨hV, hV𝒲⟩, hxV⟩ ⟨W, hW, hxW⟩ ↦ ?_⟩
    · obtain ⟨V, hV, hxV⟩ := hcov.symm ▸ mem_univ x
      exact ⟨V, ⟨hV, fun hV𝒲 ↦ hx ⟨V, hV𝒲, hxV⟩⟩, hxV⟩
    · have hVW : V ≠ W := by rintro rfl; exact hV𝒲 hW
      exact Set.disjoint_left.1 (hdisj hV (h𝒲 hW) hVW) hxV hxW
  rw [← isOpen_compl_iff, hc]
  exact isOpen_sUnion fun V hV ↦ h𝒱 V hV.1

/-- A cover of `X` by pairwise disjoint open sets, each missing `F` or missing `G`, gives a clopen
set containing `F` and missing `G`. -/
theorem exists_isClopen_of_pairwiseDisjoint_cover {𝒱 : Set (Set X)} (h𝒱 : ∀ V ∈ 𝒱, IsOpen V)
    (hcov : ⋃₀ 𝒱 = univ) (hdisj : 𝒱.PairwiseDisjoint id) {F G : Set X}
    (hmiss : ∀ V ∈ 𝒱, Disjoint V F ∨ Disjoint V G) :
    ∃ U, IsClopen U ∧ F ⊆ U ∧ Disjoint U G := by
  refine ⟨⋃₀ {V ∈ 𝒱 | Disjoint V G}, isClopen_sUnion_of_pairwiseDisjoint h𝒱 hcov hdisj
    (sep_subset _ _), fun x hx ↦ ?_, disjoint_sUnion_left.2 fun V hV ↦ hV.2⟩
  obtain ⟨V, hV, hxV⟩ := hcov.symm ▸ mem_univ x
  exact ⟨V, ⟨hV, (hmiss V hV).resolve_left fun h ↦ Set.disjoint_left.1 h hxV hx⟩, hxV⟩

/-- If the clopen sets form a base and every clopen cover has a refinement by pairwise disjoint
clopen sets, disjoint closed sets are separated by clopen sets. -/
theorem ClopenSeparated.of_disjoint_refinement
    (hb : IsTopologicalBasis {s : Set X | IsClopen s})
    (h : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsClopen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsClopen V) ∧ ⋃₀ 𝒱 = univ ∧ 𝒱.PairwiseDisjoint id ∧
        ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) :
    ClopenSeparated X := by
  intro F G hF hG hFG
  have hcover : ⋃₀ {C | IsClopen C ∧ (Disjoint C F ∨ Disjoint C G)} = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨C, hC, hxC, hCm⟩ := hb.exists_isClopen_mem_disjoint_or_disjoint hF hG hFG x
    exact ⟨C, ⟨hC, hCm⟩, hxC⟩
  obtain ⟨𝒱, h𝒱, h𝒱cov, h𝒱disj, h𝒱ref⟩ := h _ (fun C hC ↦ hC.1) hcover
  refine exists_isClopen_of_pairwiseDisjoint_cover (fun V hV ↦ (h𝒱 V hV).isOpen) h𝒱cov h𝒱disj
    fun V hV ↦ ?_
  obtain ⟨U, ⟨_, hU⟩, hVU⟩ := h𝒱ref V hV
  exact hU.imp (·.mono_left hVU) (·.mono_left hVU)
