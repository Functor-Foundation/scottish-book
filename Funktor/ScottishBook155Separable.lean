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
import FormalConjectures.ScottishBook.«155»
import FormalConjecturesForMathlib.Analysis.Normed.Affine.LocalIsometry

/-!
# Scottish Book Problem 155: the separable case (Mori's theorem)

Proof of `ScottishBook155.scottish_book_155.variants.separable`: a surjection from a separable
Banach space onto a Banach space that is isometric on a ball around every point is an isometry
(M. Mori, C. R. Math. 362 (2024), 813–816, arXiv:2308.03339). The proof is in the library
(`LocalIsometry.isometry_of_surjective_of_isometricOn`) and follows Mori: a countable cover
(separability) and Baire give a ball mapped isometrically onto a ball; Mori's Lemma 1
(`eq_self_of_isometricOn`, a Mazur–Ulam-type argument on metric midpoints); Mankiewicz's theorem,
which Mori cites and we replace by a self-contained weak local form; the last step is a clopen-set
argument instead of Mori's Lemma 2.
-/

namespace Funktor.ScottishBook155Separable

theorem scottish_book_155.variants.separable :
    type_of% ScottishBook155.scottish_book_155.variants.separable := by
  intro X Y _ _ _ _ _ _ _ U hU hloc
  exact LocalIsometry.isometry_of_surjective_of_isometricOn U hU hloc

end Funktor.ScottishBook155Separable
