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
import FormalConjectures.ScottishBook.«127»
import FormalConjectures.ScottishBook.«133»
import FormalConjecturesForMathlib.Topology.ClopenSeparation

/-!
# Problems 127 and 133: reduction to one space

Both negative answers (Engelking's commentary, Roy's space) follow from a single object: a metric
space whose clopen sets form a base but in which two disjoint closed sets are not separated by a
clopen set (`ind X = 0`, `Ind X > 0`). This file proves the two implications from the library
lemmas `ClopenSeparated.of_countable_inter` and `ClopenSeparated.of_disjoint_refinement`
(`FormalConjecturesForMathlib/Topology/ClopenSeparation.lean`); the space itself is Kulesza's
example (Trans. AMS 318 (1990)), and both main statements are proved in
`Funktor/P127/Kulesza.lean`.
-/

namespace Funktor.P127

open Set TopologicalSpace

/-- Problem 127 follows from a metric space with a clopen base in which two disjoint closed sets
are not separated by a clopen set. -/
theorem scottish_book_127_of_exists
    (h : ∃ (X : Type) (_ : MetricSpace X), IsTopologicalBasis {s : Set X | IsClopen s} ∧
      ¬ ClopenSeparated X) :
    type_of% ScottishBook127.scottish_book_127 := by
  obtain ⟨X, _, hb, hns⟩ := h
  intro hall
  exact hns (ClopenSeparated.of_countable_inter (hall X hb))

/-- Problem 133 follows from the same space. -/
theorem scottish_book_133_of_exists
    (h : ∃ (X : Type) (_ : MetricSpace X), IsTopologicalBasis {s : Set X | IsClopen s} ∧
      ¬ ClopenSeparated X) :
    type_of% ScottishBook133.scottish_book_133 := by
  obtain ⟨X, _, hb, hns⟩ := h
  intro hall
  exact hns (ClopenSeparated.of_disjoint_refinement hb (hall X))

end Funktor.P127
