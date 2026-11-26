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

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Constructions

/-!
# Spaces whose clopen sets form a base

Small inductive dimension zero (`ind X = 0`) means that the clopen sets of `X` form a base. This
file collects the closure properties used to build the classical metric spaces with `ind = 0` and
`Ind > 0` (Roy 1968, Kulesza 1990), which are subspaces of countable powers of `ω₁`.

## Main results

* `TopologicalSpace.IsTopologicalBasis.isTopologicalBasis_isClopen`: a base of clopen sets makes
  all clopen sets a base.
* `isTopologicalBasis_isClopen_of_wellFoundedLT`: in a well-ordered space with the order topology
  the clopen sets form a base (the intervals `(a, b]` are clopen).
* `isTopologicalBasis_isClopen_pi`: the same holds for an arbitrary product of such spaces.
* `Topology.IsInducing.isTopologicalBasis_isClopen`, `isTopologicalBasis_isClopen_subtype`: and
  for subspaces.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace TopologicalSpace.IsTopologicalBasis

variable {X : Type*} [TopologicalSpace X]

/-- If some base consists of clopen sets, then all clopen sets form a base. -/
theorem isTopologicalBasis_isClopen {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (h : ∀ s ∈ B, IsClopen s) : IsTopologicalBasis {s : Set X | IsClopen s} :=
  isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ hs.isOpen) fun _ _ hx hU ↦
    let ⟨v, hvB, hxv, hvU⟩ := hB.exists_subset_of_mem_open hx hU
    ⟨v, h v hvB, hxv, hvU⟩

end TopologicalSpace.IsTopologicalBasis

section WellOrder

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] [TopologicalSpace α] [OrderTopology α]

/-- In a well-ordered space, `(a, ∞)` is closed: it is `[c, ∞)` for its least element `c`. -/
theorem isClosed_Ioi_of_wellFoundedLT (a : α) : IsClosed (Ioi a) := by
  rcases (Ioi a).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isClosed_empty
  · obtain ⟨c, hc, hmin⟩ := WellFounded.has_min wellFounded_lt _ h
    have : Ioi a = Ici c := by
      ext x
      refine ⟨fun hx ↦ not_lt.1 (hmin x hx), fun hx ↦ lt_of_lt_of_le hc hx⟩
    rw [this]
    exact isClosed_Ici

/-- In a well-ordered space, `(-∞, b]` is open. -/
theorem isOpen_Iic_of_wellFoundedLT (b : α) : IsOpen (Iic b) := by
  rw [← compl_Ioi]
  exact (isClosed_Ioi_of_wellFoundedLT b).isOpen_compl

theorem isClopen_Iic_of_wellFoundedLT (b : α) : IsClopen (Iic b) :=
  ⟨isClosed_Iic, isOpen_Iic_of_wellFoundedLT b⟩

theorem isClopen_Ioi_of_wellFoundedLT (a : α) : IsClopen (Ioi a) :=
  ⟨isClosed_Ioi_of_wellFoundedLT a, isOpen_Ioi⟩

theorem isClopen_Ioc_of_wellFoundedLT (a b : α) : IsClopen (Ioc a b) := by
  rw [← Ioi_inter_Iic]
  exact (isClopen_Ioi_of_wellFoundedLT a).inter (isClopen_Iic_of_wellFoundedLT b)

/-- The clopen sets of a well-ordered space with the order topology form a base. -/
theorem isTopologicalBasis_isClopen_of_wellFoundedLT :
    IsTopologicalBasis {s : Set α | IsClopen s} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ hs.isOpen) fun x U hx hU ↦ ?_
  by_cases hmin : ∃ l, l < x
  · obtain ⟨l', hl'⟩ := hmin
    have hU' : U ∈ 𝓝[≤] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)
    obtain ⟨l, hl, hlU⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hl').1 hU'
    exact ⟨Ioc l x, isClopen_Ioc_of_wellFoundedLT l x, ⟨hl, le_rfl⟩, hlU⟩
  · simp only [not_exists, not_lt] at hmin
    refine ⟨Iic x, isClopen_Iic_of_wellFoundedLT x, le_rfl, fun y hy ↦ ?_⟩
    rw [le_antisymm hy (hmin y)]
    exact hx

end WellOrder

section Constructions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The clopen sets of a product form a base if they do in every factor. -/
theorem isTopologicalBasis_isClopen_pi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    (h : ∀ i, IsTopologicalBasis {s : Set (Z i) | IsClopen s}) :
    IsTopologicalBasis {s : Set (∀ i, Z i) | IsClopen s} := by
  refine (isTopologicalBasis_pi h).isTopologicalBasis_isClopen ?_
  rintro _ ⟨U, F, hU, rfl⟩
  exact ⟨isClosed_set_pi fun i hi ↦ (hU i hi).isClosed,
    isOpen_set_pi F.finite_toSet fun i hi ↦ (hU i hi).isOpen⟩

/-- The clopen sets form a base of a space inducing into a space whose clopen sets form a base. -/
theorem Topology.IsInducing.isTopologicalBasis_isClopen {f : X → Y} (hf : IsInducing f)
    (h : IsTopologicalBasis {s : Set Y | IsClopen s}) :
    IsTopologicalBasis {s : Set X | IsClopen s} := by
  refine (h.isInducing hf).isTopologicalBasis_isClopen ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hs.preimage hf.continuous

/-- The clopen sets of a subspace form a base if they do in the ambient space. -/
theorem isTopologicalBasis_isClopen_subtype (h : IsTopologicalBasis {s : Set X | IsClopen s})
    (p : X → Prop) : IsTopologicalBasis {s : Set (Subtype p) | IsClopen s} :=
  IsInducing.subtypeVal.isTopologicalBasis_isClopen h

end Constructions
