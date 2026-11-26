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
import FormalConjectures.ScottishBook.«122»
import FormalConjecturesForMathlib.Analysis.Normed.DvoretzkyRogers

/-!
# Scottish Book Problem 122: proof

The Dvoretzky–Rogers theorem (`DvoretzkyRogers.exists_summable_not_summable_norm`, proved in the
library from the Dvoretzky–Rogers lemma by a maximal-volume ellipsoid argument).
-/

namespace Funktor.ScottishBook122

theorem scottish_book_122 : type_of% ScottishBook122.scottish_book_122 := by
  intro E _ _ _ hE
  exact DvoretzkyRogers.exists_summable_not_summable_norm E hE

end Funktor.ScottishBook122
