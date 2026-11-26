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
import FormalConjectures.ScottishBook.«160»
import FormalConjecturesForMathlib.Topology.Algebra.Group.ConnectedOfOpenSubgroups

/-!
# Scottish Book Problem 160: compact `ε`-generated metric groups are connected

Proofs of `ScottishBook160.scottish_book_160.variants.locallyCompact` and `variants.compact`. An
open subgroup of an `ε`-generated metric group contains a ball around `1`, hence all products of
`ε`-small elements, so it is the whole group. A locally compact group in which every open subgroup
is the whole group is connected (library lemma
`IsTopologicalGroup.connectedSpace_of_forall_isOpen_subgroup`; the argument is van Dantzig's).
The compact case is a special case.
-/

open ScottishBook160

namespace Funktor.ScottishBook160

/-- Scottish Book Problem 160 (1) for locally compact groups (Mycielski's commentary): an
`ε`-generated locally compact metric group is connected. An open subgroup contains a ball around
`1`, hence all products of `ε`-small elements, so it is the whole group; then
`IsTopologicalGroup.connectedSpace_of_forall_isOpen_subgroup` (library) applies. -/
theorem scottish_book_160.variants.locallyCompact :
    ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G],
      IsEpsGenerated G → ConnectedSpace G := by
  intro G _ _ _ _ hG
  refine IsTopologicalGroup.connectedSpace_of_forall_isOpen_subgroup fun H hH ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hH 1 H.one_mem
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨l, hl, rfl⟩ := hG ε hε g
  exact Subgroup.list_prod_mem (K := H) fun x hx ↦ hball (Metric.mem_ball.2 (hl x hx))

/-- Scottish Book Problem 160 (1) for compact groups: an `ε`-generated compact metric group is
connected (a special case of `scottish_book_160.variants.locallyCompact`). -/
theorem scottish_book_160.variants.compact :
    ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G],
      IsEpsGenerated G → ConnectedSpace G :=
  fun G _ _ _ _ hG ↦ scottish_book_160.variants.locallyCompact G hG

end Funktor.ScottishBook160
