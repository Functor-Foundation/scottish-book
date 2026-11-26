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
import FormalConjectures.ScottishBook.«139»
import Funktor.ScottishBook139Sequence

/-!
# Scottish Book Problem 139: proof of the main statement

The main statement is the case of a constant sequence in von Neumann's theorem (b)
(`Funktor.ScottishBook139Sequence`): a continuous map is Borel measurable. There, with a finite
measure `γ` without atoms and positive on open sets, the measure
`ρ = ∑_w 2^{-(code w + 1)} γ(w(·))` over words `w` in the maps (for one map `f` every word is an
iterate of `f`) satisfies `ρ(M) = 0 → ρ(f(M)) = 0`, and our Oxtoby–Ulam type theorem
(`OxtobyUlam` in the library) gives a homeomorphism `h` with `h_* ρ` and Lebesgue measure mutually
absolutely continuous, so `h ∘ f ∘ h⁻¹` maps Lebesgue null sets to Lebesgue null sets.
-/

namespace Funktor.ScottishBook139Main

theorem scottish_book_139 : type_of% ScottishBook139.scottish_book_139 := by
  intro n f hf hinj
  obtain ⟨h, hh⟩ := Funktor.ScottishBook139Sequence.scottish_book_139.variants.sequence n
    (fun _ ↦ f) (fun _ ↦ hf.measurable) (fun _ ↦ hinj)
  exact ⟨h, hh 0⟩

end Funktor.ScottishBook139Main
