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
import FormalConjectures.ScottishBook.«49»
import FormalConjecturesForMathlib.Analysis.Normed.Module.CantorUniversal

/-!
# Scottish Book Problem 49 (ii): a space with a basis universal for spaces with a basis

Proof of `ScottishBook49.scottish_book_49.parts.ii` with `U = C(ℕ → Bool, ℝ)`, the continuous
functions on the Cantor space (the classical answer of Banach and Mazur, as cited in the
commentary, uses `C[0, 1]`). The ingredients are in the library (`CantorUniversal`): indicators of
cylinders form a (monotone) Schauder basis of `C(ℕ → Bool, ℝ)`, every separable normed space
embeds isometrically (Banach–Alaoglu, metrizability of the weak-* dual ball on a separable space,
Hausdorff–Alexandroff, Hahn–Banach), and a space with a Schauder basis is separable.
-/

namespace Funktor.ScottishBook49ii

open CantorUniversal

theorem scottish_book_49.parts.ii : type_of% ScottishBook49.scottish_book_49.parts.ii :=
  ⟨C(ℕ → Bool, ℝ), inferInstance, inferInstance, inferInstance, ⟨cantorBasis⟩,
    fun E _ _ _ ⟨b⟩ ↦ by
      have := separableSpace_of_schauderBasis b
      exact exists_linearIsometry_cantor E⟩

end Funktor.ScottishBook49ii
