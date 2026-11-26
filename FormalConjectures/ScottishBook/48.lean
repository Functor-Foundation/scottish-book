/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 48 (Mazur, Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 48.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 48 and its
  addendum (Mazur, February 15, 1939: "The answer is affirmative", unpublished).
- [Sch30] J. Schreier, *Ein Gegenbeispiel zur Theorie der schwachen Konvergenz*, Studia Math. 2
  (1930), 58–62 (J. Diestel's commentary in Mauldin (2015), p. 125, prints the pages as 58–67).
- [Far74] N. Farnum, *The Banach–Saks theorem in C(S)*, Canad. J. Math. 26 (1974), 91–97.
- [BP60] C. Bessaga, A. Pełczyński, *Spaces of continuous functions. IV: On isomorphical
  classification of spaces of continuous functions*, Studia Math. 19 (1960), 53–62.
- [HLP09] P. Hájek, G. Lancien, A. Procházka, *Weak\* dentability index of spaces `C([0, α])`*,
  J. Math. Anal. Appl. 353 (2009), 239–243, arXiv:0901.0681 (Theorem 1).
-/

@[expose] public section

namespace ScottishBook48

/--
Let `E` be a countable, closed and bounded set of reals, and `W` the space of continuous real
functions on `E` with the norm `‖f‖ = max |f(x)|`. Is `W` isomorphic to the space `c` of all
convergent sequences?

We model `c` as `C(OnePoint ℕ, ℝ)` (a convergent sequence is a continuous function on `ℕ ∪ {∞}`;
the sup norms agree). Both spaces carry the compact-open topology, which on a compact domain is
the topology of uniform convergence, so `≃L[ℝ]` is isomorphism of Banach spaces. `E` is assumed
infinite: for finite `E` the space is finite dimensional and the answer is trivially no.

The addendum records an affirmative answer by Mazur (unpublished); the statement below says the
opposite. The negative answer comes from Schreier's example [Sch30], as J. Diestel's commentary
(Mauldin (2015), p. 125) points out: on a countable compact set with nonempty `ω`-th derived set
there is a bounded, pointwise null sequence of continuous functions none of whose subsequences has
norm-convergent arithmetic means, while in `c` every such sequence has one. By the
Bessaga–Pełczyński classification [BP60] (`C([0, α]) ≅ C([0, β])` iff `β < α ^ ω` for
`ω ≤ α ≤ β < ω₁`, Theorem 1 of [HLP09]) the set `E = [0, ω ^ ω]` (Diestel's example), embedded
order-continuously in `ℝ`, gives `C(E) ≇ c`. Together with the Mazurkiewicz–Sierpiński
classification of countable compact sets (`E ≅ [0, ω ^ α · k]`) it follows that for infinite `E`
the affirmative answer holds exactly when the Cantor–Bendixson rank of `E` is finite.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_48 :
    ¬ ∀ E : Set ℝ, E.Countable → IsClosed E → Bornology.IsBounded E → E.Infinite →
      Nonempty (C(E, ℝ) ≃L[ℝ] C(OnePoint ℕ, ℝ)) := by
  sorry

end ScottishBook48
