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

public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Order.WellFounded

/-!
# Infima in well-founded complete lattices are attained on finite subfamilies

In a complete lattice without infinite strictly descending chains (`WellFoundedLT`), the infimum
of any family is already the infimum of a finite subfamily: take a finite subfamily whose infimum
is minimal; adding one more member cannot make it smaller. Dually for suprema under
`WellFoundedGT`. A typical instance is the lattice of subspaces of a finite-dimensional vector
space (more generally, submodules of an Artinian module).

## Main statements

* `WellFoundedLT.exists_finset_iInf_eq`: `∃ s : Finset ι, ⨅ i ∈ s, f i = ⨅ i, f i`.
* `WellFoundedGT.exists_finset_iSup_eq`: `∃ s : Finset ι, ⨆ i ∈ s, f i = ⨆ i, f i`.
-/

@[expose] public section

variable {α ι : Type*} [CompleteLattice α]

/-- In a complete lattice with no infinite strictly descending chains, the infimum of a family is
attained on a finite subfamily. -/
theorem WellFoundedLT.exists_finset_iInf_eq [WellFoundedLT α] (f : ι → α) :
    ∃ s : Finset ι, ⨅ i ∈ s, f i = ⨅ i, f i := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (wellFounded_lt (α := α)).has_min
    (Set.range fun s : Finset ι ↦ ⨅ i ∈ s, f i) ⟨_, ∅, rfl⟩
  refine ⟨s, le_antisymm (le_iInf fun j ↦ ?_) (le_iInf₂ fun i _ ↦ iInf_le _ i)⟩
  have hle : ⨅ i ∈ insert j s, f i ≤ ⨅ i ∈ s, f i := by
    rw [Finset.iInf_insert]
    exact inf_le_right
  rw [← eq_of_le_of_not_lt hle (hs _ ⟨insert j s, rfl⟩), Finset.iInf_insert]
  exact inf_le_left

/-- In a complete lattice with no infinite strictly ascending chains, the supremum of a family is
attained on a finite subfamily. -/
theorem WellFoundedGT.exists_finset_iSup_eq [WellFoundedGT α] (f : ι → α) :
    ∃ s : Finset ι, ⨆ i ∈ s, f i = ⨆ i, f i :=
  WellFoundedLT.exists_finset_iInf_eq (α := αᵒᵈ) f
