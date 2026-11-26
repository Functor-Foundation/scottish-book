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
import FormalConjectures.ScottishBook.«77»
import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Cancellation

/-!
# Scottish Book Problem 77 (b) for compact spaces

Compact metric spaces with isometric `ℓ²`-squares are isometric. This is the compact case of
Theorem A (for `n = 2`) of A. Lytchak, *A question of Ulam and a theorem of de Rham*,
arXiv:2610.00200 (2026, preprint, not refereed). The proof is
`Metric.L2Splitting.nonempty_isometryEquiv_of_sq` in
`FormalConjecturesForMathlib/Topology/MetricSpace/L2Splitting/`: Sections 2–4 of the preprint
(common refinement, linearisation, `L`-projections) and parts of Section 6 (the Boolean algebra
of splittings, parallel fibres, compactness) are formalised step by step, while Corollary 2.2
(uniqueness of decompositions) is replaced by an argument with multisets of atom types; the
atomicity of the Boolean algebra of splittings (stated right after Lemma 6.3, where the preprint
cites a theorem of Papert Strauss) and the end of the proof of Theorem A (Section 7, countable
products and Hall's theorem) are replaced by our own arguments: a separated-sequence argument for
atomicity, and a Gromov-Hausdorff approximation by the finitely many atoms of squared diameter at
least `ε`.

The finite case `scottish_book_77.variants.finite`, which also follows from the unique-decomposition
theorem of Avgustinovich and Fon-Der-Flaass (European J. Combin. 21 (2000)), follows at once.
-/

namespace Funktor.ScottishBook77

theorem scottish_book_77.variants.compact :
    type_of% ScottishBook77.scottish_book_77.variants.compact := by
  intro A B _ _ _ _ ⟨e⟩
  exact Metric.L2Splitting.nonempty_isometryEquiv_of_sq e

/-- The finite case is a special case of the compact one. -/
theorem scottish_book_77.variants.finite :
    type_of% ScottishBook77.scottish_book_77.variants.finite := by
  intro A B _ _ _ _ ⟨e⟩
  exact Metric.L2Splitting.nonempty_isometryEquiv_of_sq e

end Funktor.ScottishBook77
