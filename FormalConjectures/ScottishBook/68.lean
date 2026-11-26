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
# Scottish Book Problem 68 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 68. The 1981
  commentary calls the problem unsolved and suggests discarding lower-dimensional sections; the
  second-edition commentary by L. Montejano (2015, pp. 148–149) reports the solution below.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 68.
- [Mo90] L. Montejano, Comment. Math. Helv. 65 (1990), 462–473.
-/

@[expose] public section

namespace ScottishBook68

/--
An `n`-dimensional manifold `R` has the property that every section of its boundary by a
hyperplane is an `(n - 2)`-dimensional sphere. Prove that `R` is convex. (Settled for `n = 3` by
Schreier.)

Read literally, the hypothesis holds for no bounded `R` (hyperplanes missing `R` or supporting it
meet the boundary in nothing, a point or a face), so the statement is vacuous. We state the natural
reading: every hyperplane meeting the interior of a compact body `R ⊆ ℝⁿ` (`n ≥ 3`) cuts its boundary
in a set homeomorphic to the `(n - 2)`-sphere. Positive: this reading was proved by Montejano [Mo90]
(as reported in the second-edition commentary).
-/
@[category research solved, AMS 52 57]
theorem scottish_book_68 (n : ℕ) (hn : 3 ≤ n) (R : Set (EuclideanSpace ℝ (Fin n)))
    (hR : IsCompact R) (hint : closure (interior R) = R) (hne : (interior R).Nonempty)
    (hsec : ∀ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ), v ≠ 0 →
      (interior R ∩ {x | inner ℝ x v = c}).Nonempty →
      Nonempty (↥(frontier R ∩ {x | inner ℝ x v = c}) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) :
    Convex ℝ R := by
  sorry

end ScottishBook68
