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
# Scottish Book Problem 64 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 64, p. 145;
  commentary by W. A. Beyer, p. 146.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 64 and its
  addendum (Eidelheit, January 11, 1936).
- M. Eidelheit, *Zur Theorie der konvexen Mengen in linearen normierten Räumen*, Studia Math. 6
  (1936), 104–111.
- S. Kakutani, *Ein Beweis des Satzes von Eidelheit über konvexe Mengen*, Proc. Imp. Acad. 13
  (1937), 93–94.
- F. A. Valentine, *Convex Sets*, McGraw-Hill (1964), p. 66 (finite-dimensional separation).
-/

@[expose] public section

namespace ScottishBook64

/-- A convex body in the book's sense: a closed, bounded, convex set with interior points (not
Mathlib's `ConvexBody`, which is compact). -/
def IsConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) : Prop :=
  Convex ℝ A ∧ IsClosed A ∧ Bornology.IsBounded A ∧ (interior A).Nonempty

/--
In a Banach space two convex bodies `A`, `B` are at positive distance. Is there a hyperplane
separating them, i.e. a nonzero continuous linear functional `f` and a constant `c` with `A` on
the side `f ≤ c` and `B` on the side `f ≥ c`? (In Banach's terminology a linear functional is
continuous; a linear functional bounded on one side of a convex body is continuous anyway.)

Answered affirmatively; the addendum (Eidelheit, January 11, 1936) proves more: it suffices that
the bodies have no common interior points (`variants.eidelheit`).
-/
@[category research solved, question, AMS 46 52]
theorem scottish_book_64 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A B : Set E) (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hdist : ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    ∃ (f : E →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ a ∈ A, f a ≤ c) ∧ ∀ b ∈ B, c ≤ f b := by
  sorry

/-- Eidelheit's addendum: convex bodies without common interior points can be separated
(completeness is not needed). This is a special case of Eidelheit's theorem (Studia Math. 6, 1936),
where one convex set has interior points and the other misses them; see Mathlib's
`geometric_hahn_banach_of_nonempty_interior`. -/
@[category research solved, AMS 46 52]
theorem scottish_book_64.variants.eidelheit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set E) (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hint : Disjoint (interior A) (interior B)) :
    ∃ (f : E →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ a ∈ A, f a ≤ c) ∧ ∀ b ∈ B, c ≤ f b := by
  sorry

/-- Strict separation (a textbook strengthening, not in the book): convex sets at positive
distance, with no closedness, boundedness, interior points, nonemptiness or completeness assumed,
are strictly separated, `f ≤ c` on `A` and `d ≤ f` on `B` with `c < d`. -/
@[category textbook, AMS 46 52]
theorem scottish_book_64.variants.strict (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set E) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hdist : ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    ∃ (f : E →L[ℝ] ℝ) (c d : ℝ), c < d ∧ (∀ a ∈ A, f a ≤ c) ∧ ∀ b ∈ B, d ≤ f b := by
  sorry

end ScottishBook64
