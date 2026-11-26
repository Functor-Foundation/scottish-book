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
import FormalConjectures.ScottishBook.«29»
import FormalConjecturesForMathlib.Topology.Homeomorph.Circle.Simple

/-!
# Scottish Book Problem 29 for the circle: proof

Simplicity of the group of homeomorphisms of the circle isotopic to the identity (Schreier and
Ulam, as recorded in the problem): the library theorem `HomeoCircle.mem_closure_conj` (lifts to
order automorphisms of `ℝ` commuting with `x ↦ x + 1`, Anderson's trick, the commutator trick,
fragmentation, descent through the covering `ℝ → S¹`).
-/

namespace Funktor.ScottishBook29Circle

theorem scottish_book_29_circle : type_of% ScottishBook29.scottish_book_29.variants.circle :=
  fun _ _ hg hh hg1 ↦ HomeoCircle.mem_closure_conj hg hh hg1

end Funktor.ScottishBook29Circle
