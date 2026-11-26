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
import FormalConjectures.ScottishBook.«108»
import FormalConjecturesForMathlib.Analysis.Normed.Module.SchauderBasisPerturb

/-!
# Scottish Book Problem 108: a Schauder basis inside a dense set

Proof of `ScottishBook108.scottish_book_108` and its variants by the classical perturbation
argument of Krein, Milman and Rutman (1940); the book records only Krein's affirmative answer,
without an argument. Pick `yₙ ∈ H` with `‖coordₙ‖ · ‖yₙ - bₙ‖ ≤ 2⁻⁽ⁿ⁺²⁾`. The operator
`K = Σ coordₙ(·) (yₙ - bₙ)` has norm at most `1 / 2`, so `T = 1 + K` is invertible (Neumann
series), and `T bⱼ = yⱼ` by biorthogonality; the image of a Schauder basis under an isomorphism is
a Schauder basis. The argument works over any nontrivially normed field and is the library lemma
`SchauderBasis.exists_forall_mem_of_dense`.
-/

namespace Funktor.ScottishBook108

theorem scottish_book_108 : type_of% ScottishBook108.scottish_book_108 :=
  fun _ _ _ _ b _ hH ↦ b.exists_forall_mem_of_dense hH

theorem scottish_book_108_linear : type_of% ScottishBook108.scottish_book_108.variants.linear :=
  fun _ _ _ _ b _ hH ↦ b.exists_forall_mem_of_dense hH

theorem scottish_book_108_complex : type_of% ScottishBook108.scottish_book_108.variants.complex :=
  fun _ _ _ _ b _ hH ↦ b.exists_forall_mem_of_dense hH

end Funktor.ScottishBook108
