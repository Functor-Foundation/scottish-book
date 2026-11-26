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
# Scottish Book Problem 59 (Ruziewicz): squaring the square

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 59, pp. 138–144
  (commentary by P. J. Federico).
- [Sp39] R. Sprague, *Beispiel einer Zerlegung des Quadrats in lauter verschiedene Quadrate*,
  Math. Z. 45 (1939), 607–608.
- [Mo25] Z. Moroń, *O rozkładach prostokątów na kwadraty*, Przegląd Mat. Fiz. 3 (1925),
  152–153.
- [Du78] A. J. W. Duijvestijn, *Simple perfect squared square of lowest order*,
  J. Combin. Theory Ser. B 25 (1978), 240–243.
- [DFL82] A. J. W. Duijvestijn, P. J. Federico, P. Leeuw, *Compound perfect squares*,
  Amer. Math. Monthly 89 (1982), 15–32.
-/

@[expose] public section

namespace ScottishBook59

/-- The closed axis-parallel square with lower-left corner $(x, y)$ and side $s$. -/
def square (x y s : ℝ) : Set (ℝ × ℝ) := Set.Icc x (x + s) ×ˢ Set.Icc y (y + s)

/-- The open axis-parallel square with lower-left corner $(x, y)$ and side $s$. -/
def openSquare (x y s : ℝ) : Set (ℝ × ℝ) := Set.Ioo x (x + s) ×ˢ Set.Ioo y (y + s)

/-- The unit square can be dissected into $n$ squares of pairwise different sizes. -/
def IsPerfectSquaredSquare (n : ℕ) : Prop :=
  ∃ x y s : Fin n → ℝ, (∀ i, 0 < s i) ∧ Function.Injective s ∧
    Pairwise (fun i j => Disjoint (openSquare (x i) (y i) (s i)) (openSquare (x j) (y j) (s j))) ∧
    (⋃ i, square (x i) (y i) (s i)) = square 0 0 1

/--
Can a square be dissected into finitely many (at least two) squares, no two of the same size?

Answered positively by Sprague [Sp39].
-/
@[category research solved, question, AMS 5 52]
theorem scottish_book_59 : ∃ n ≥ 2, IsPerfectSquaredSquare n := by
  sorry

/-- The smallest number of squares in such a dissection is 21: the unique simple perfect squared
square of order 21 and none of lower order [Du78], while compound perfect squared squares need at
least 24 squares (Willcocks 1948, minimality by computer search, see [DFL82] and the commentary,
p. 141). -/
@[category research solved, AMS 5 52]
theorem scottish_book_59.variants.minimal : IsLeast {n | 2 ≤ n ∧ IsPerfectSquaredSquare n} 21 := by
  sorry

/-- The closed rectangle $[0, a] \times [0, b]$ can be dissected into $n$ squares of pairwise
different sizes. -/
def IsPerfectSquaredRectangle (n : ℕ) (a b : ℝ) : Prop :=
  ∃ x y s : Fin n → ℝ, (∀ i, 0 < s i) ∧ Function.Injective s ∧
    Pairwise (fun i j => Disjoint (openSquare (x i) (y i) (s i)) (openSquare (x j) (y j) (s j))) ∧
    (⋃ i, square (x i) (y i) (s i)) = Set.Icc 0 a ×ˢ Set.Icc 0 b

/--
The rectangle version: Moroń [Mo25] reports that Ruziewicz asked whether a rectangle can be made up
of squares all different (Mauldin 2015, p. 138); the commentary (p. 139) adds that the square
question is documented only later. The condition `a ≠ b` (the rectangle is not a square) is our
choice, to keep this variant distinct from the main statement.

Answered positively by Moroń [Mo25], who gave two such rectangles.
-/
@[category research solved, AMS 5 52]
theorem scottish_book_59.variants.rectangle :
    ∃ n ≥ 2, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ IsPerfectSquaredRectangle n a b := by
  sorry

end ScottishBook59
