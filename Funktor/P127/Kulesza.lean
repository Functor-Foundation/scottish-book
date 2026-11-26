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
import Funktor.P127.ClopenSeparation
import FormalConjecturesForMathlib.Topology.MetricSpace.KuleszaSpace

/-!
# Problems 127 and 133: negative answers via Kulesza's space

Kulesza's example `E3` (Trans. AMS 318 (1990), §V; a variant with a labelling function in place
of his sets `A_i`), built in the library
(`FormalConjecturesForMathlib/Topology/MetricSpace/KuleszaSpace.lean`) over the plane with a
Bernstein set, is metrizable (Frink's theorem), has a base of clopen sets, and contains two
disjoint closed sets that no clopen set separates. By the reductions in
`Funktor/P127/ClopenSeparation.lean` this answers both problems in the negative:

* 127: in a metric space with a clopen base, a closed set need not be a countable intersection of
  clopen sets;
* 133: a clopen cover of a metric space need not have a clopen refinement by pairwise disjoint
  sets.
-/

namespace Funktor.P127

open Set TopologicalSpace

/-- A metric space with a clopen base in which two disjoint closed sets are not separated by a
clopen set (`ind X = 0 < Ind X`). -/
theorem exists_metricSpace_not_clopenSeparated :
    ∃ (X : Type) (_ : MetricSpace X), IsTopologicalBasis {s : Set X | IsClopen s} ∧
      ¬ ClopenSeparated X := by
  obtain ⟨B, c, h⟩ := KuleszaSpace.exists_not_clopenSeparated_plane
  exact ⟨KuleszaSpace.E3 B c, metrizableSpaceMetric _, KuleszaSpace.isTopologicalBasis_isClopen, h⟩

/-- **Scottish Book Problem 127**: negative answer. -/
theorem scottish_book_127 : type_of% ScottishBook127.scottish_book_127 :=
  scottish_book_127_of_exists exists_metricSpace_not_clopenSeparated

/-- **Scottish Book Problem 133**: negative answer. -/
theorem scottish_book_133 : type_of% ScottishBook133.scottish_book_133 :=
  scottish_book_133_of_exists exists_metricSpace_not_clopenSeparated

example : type_of% scottish_book_127 = type_of% ScottishBook127.scottish_book_127 := rfl
example : type_of% scottish_book_133 = type_of% ScottishBook133.scottish_book_133 := rfl

end Funktor.P127
