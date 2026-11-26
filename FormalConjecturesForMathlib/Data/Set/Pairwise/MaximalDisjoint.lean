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

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Zorn

/-!
# Maximal pairwise disjoint subfamilies

By Zorn's lemma every family `C` of indices has a subfamily `M` on which `f` is pairwise disjoint
and which is maximal: every `c ∈ C` with `f c ≠ ⊥` meets some `f m`, `m ∈ M`.

* `Set.exists_subset_pairwiseDisjoint_forall_not_disjoint`: the statement in a partial order
  with a bottom element;
* `Set.exists_subset_pairwiseDisjoint_forall_inter_nonempty`: the version for families of sets.

This is the combinatorial core of Oxtoby's proof that the second player in the Banach–Mazur game
wins only when the target is comeagre (in Mazur's form: `B` wins only for meagre `E`).
-/

@[expose] public section

namespace Set

variable {ι α : Type*}

/-- Every family `C` has a subfamily `M` on which `f` is pairwise disjoint and which is maximal:
each `c ∈ C` with `f c ≠ ⊥` is not disjoint from some `f m` with `m ∈ M`. -/
theorem exists_subset_pairwiseDisjoint_forall_not_disjoint [PartialOrder α] [OrderBot α]
    (C : Set ι) (f : ι → α) :
    ∃ M ⊆ C, M.PairwiseDisjoint f ∧ ∀ c ∈ C, f c ≠ ⊥ → ∃ m ∈ M, ¬Disjoint (f c) (f m) := by
  obtain ⟨M, hM⟩ := zorn_subset {M : Set ι | M ⊆ C ∧ M.PairwiseDisjoint f} fun ch hch hc ↦
    ⟨⋃₀ ch, ⟨sUnion_subset fun M hM ↦ (hch hM).1, by
      rintro a ⟨A, hA, ha⟩ b ⟨B, hB, hb⟩ hab
      rcases hc.total hA hB with h | h
      · exact (hch hB).2 (h ha) hb hab
      · exact (hch hA).2 ha (h hb) hab⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
  refine ⟨M, hM.prop.1, hM.prop.2, fun c hc hne ↦ ?_⟩
  by_contra hdis
  push Not at hdis
  have hcM : c ∉ M := fun h ↦ hne (disjoint_self.1 (hdis c h))
  have hbig : insert c M ∈ {M : Set ι | M ⊆ C ∧ M.PairwiseDisjoint f} :=
    ⟨insert_subset hc hM.prop.1, hM.prop.2.insert fun m hm _ ↦ hdis m hm⟩
  exact hcM (hM.mem_of_prop_insert hbig)

/-- Every family `C` of indices has a subfamily `M` on which the sets `f i` are pairwise disjoint
and which is maximal: each `c ∈ C` with `f c` nonempty meets some `f m` with `m ∈ M`. -/
theorem exists_subset_pairwiseDisjoint_forall_inter_nonempty {β : Type*} (C : Set ι)
    (f : ι → Set β) :
    ∃ M ⊆ C, M.PairwiseDisjoint f ∧ ∀ c ∈ C, (f c).Nonempty → ∃ m ∈ M, (f c ∩ f m).Nonempty := by
  obtain ⟨M, hMC, hM, hmax⟩ := exists_subset_pairwiseDisjoint_forall_not_disjoint C f
  refine ⟨M, hMC, hM, fun c hc hne ↦ ?_⟩
  obtain ⟨m, hm, hcm⟩ := hmax c hc hne.ne_empty
  exact ⟨m, hm, not_disjoint_iff_nonempty_inter.1 hcm⟩

end Set
