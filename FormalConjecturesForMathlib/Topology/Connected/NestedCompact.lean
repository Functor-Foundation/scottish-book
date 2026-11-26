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

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Nested intersections of compact connected sets

`isConnected_iInter_of_antitone`: in a Hausdorff space, the intersection of a decreasing sequence
of compact connected sets is connected (and nonempty). Used for Problem 134 of the Scottish Book
(the Knaster continuum as an inverse limit).

The proof uses two auxiliary lemmas:

* `Set.disjoint_of_subset_of_inter_subset`: if `s ⊆ U`, `v ∩ s ⊆ V` and `U`, `V` are disjoint,
  then `s` and `v` are disjoint;
* `Antitone.exists_subset_of_iInter_subset`: if the intersection of a decreasing sequence of
  compact closed sets lies in an open set `W`, then some member of the sequence lies in `W`.
-/

@[expose] public section

open Set

/- ### Auxiliary lemmas -/

/-- If `s ⊆ U`, the part of `v` inside `s` lies in `V`, and `U`, `V` are disjoint, then `s` and
`v` are disjoint. -/
lemma Set.disjoint_of_subset_of_inter_subset {α : Type*} {s v U V : Set α} (hsU : s ⊆ U)
    (hvV : v ∩ s ⊆ V) (hUV : Disjoint U V) : Disjoint s v :=
  disjoint_left.2 fun _ hs hv ↦ hUV.notMem_of_mem_left (hsU hs) (hvV ⟨hv, hs⟩)

/-- If the intersection of a decreasing sequence of compact closed sets lies in an open set `W`,
then some member of the sequence already lies in `W`. -/
lemma Antitone.exists_subset_of_iInter_subset {X : Type*} [TopologicalSpace X] {Q : ℕ → Set X}
    (hQ : Antitone Q) (hc : ∀ n, IsCompact (Q n)) (hcl : ∀ n, IsClosed (Q n)) {W : Set X}
    (hW : IsOpen W) (h : ⋂ n, Q n ⊆ W) : ∃ m, Q m ⊆ W :=
  exists_subset_nhds_of_isCompact' hQ.directed_ge hc hcl fun _ hx ↦ hW.mem_nhds (h hx)

/- ### Main result -/

/-- A decreasing sequence of compact connected sets in a Hausdorff space has a connected
intersection. -/
lemma isConnected_iInter_of_antitone {X : Type*} [TopologicalSpace X] [T2Space X]
    {Q : ℕ → Set X} (hQ : Antitone Q) (hc : ∀ n, IsCompact (Q n)) (hconn : ∀ n, IsConnected (Q n)) :
    IsConnected (⋂ n, Q n) := by
  have hcl : IsClosed (⋂ n, Q n) := isClosed_iInter fun n ↦ (hc n).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Q
    (fun n ↦ hQ (Nat.le_succ n)) (fun n ↦ (hconn n).nonempty) (hc 0) fun n ↦ (hc n).isClosed, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hcl]
  intro u v hu hv huv hdisj
  obtain ⟨U, V, hUo, hVo, hUu, hVv, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact ((hc 0).inter_left hu) ((hc 0).inter_left hv)
      (disjoint_of_subset inter_subset_left inter_subset_left hdisj)
  have hS0 : ⋂ n, Q n ⊆ Q 0 := iInter_subset _ 0
  have huU : u ∩ ⋂ n, Q n ⊆ U := (inter_subset_inter_right _ hS0).trans hUu
  have hvV : v ∩ ⋂ n, Q n ⊆ V := (inter_subset_inter_right _ hS0).trans hVv
  obtain ⟨m, hm⟩ := hQ.exists_subset_of_iInter_subset hc (fun n ↦ (hc n).isClosed)
    (hUo.union hVo) fun x hx ↦ (huv hx).imp (fun h ↦ huU ⟨h, hx⟩) fun h ↦ hvV ⟨h, hx⟩
  rcases (hconn m).isPreconnected.subset_or_subset hUo hVo hUV hm with h | h
  · exact Or.inl <| Disjoint.subset_left_of_subset_union huv <|
      disjoint_of_subset_of_inter_subset ((iInter_subset _ m).trans h) hvV hUV
  · exact Or.inr <| Disjoint.subset_right_of_subset_union huv <|
      disjoint_of_subset_of_inter_subset ((iInter_subset _ m).trans h) huU hUV.symm
