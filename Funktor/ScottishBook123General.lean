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
import FormalConjectures.ScottishBook.«123»
import FormalConjecturesForMathlib.MeasureTheory.Measure.HamSandwich

/-!
# Scottish Book Problem 123: the ham sandwich theorem in every dimension

Proof of `ScottishBook123.scottish_book_123`: the case of Lebesgue measure on
`EuclideanSpace ℝ (Fin n)` of the library theorem `MeasureTheory.exists_bisecting_hyperplane`
(proved there from the Borsuk–Ulam theorem for the cube,
`BorsukUlam.exists_zero_of_odd_on_boundary`, itself proved from Tucker's lemma). Measurability of
the sets is not needed.
-/

open MeasureTheory

namespace Funktor.ScottishBook123General

theorem scottish_book_123 : type_of% ScottishBook123.scottish_book_123 := by
  intro n hn A hfin
  exact exists_bisecting_hyperplane volume hn (finrank_euclideanSpace_fin) A hfin

end Funktor.ScottishBook123General
