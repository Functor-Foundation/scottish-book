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
# Scottish Book entry 147 (Auerbach, Mazur; theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 147, p. 246 (no
  commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 147 ("Theorem:
  Auerbach-Mazur (Problem: Mazur)", September 4, 1936).
-/

@[expose] public section

namespace ScottishBook147

/-- The triangle wave of period `2c`: the coordinate of a billiard ball moving with unit speed along
an axis between walls at `0` and `c`, starting at `0`. It is the distance from `t` to the nearest
even multiple of `c`. -/
noncomputable def tri (c t : ℝ) : ℝ := |t - 2 * c * round (t / (2 * c))|

/--
A billiard ball leaves a corner of a rectangular table with rational ratio of sides at the angle
`45°`. After finitely many reflections from the cushions, will it come to one of the remaining
three corners? (Recorded in the book as a theorem of Auerbach and Mazur.)

We model the motion by unfolding the reflections: on the table `[0, a] × [0, b]`, starting at the
corner `(0, 0)` in direction `(1, 1)`, the position at time `t` is `(tri a t, tri b t)`.
-/
@[category research solved, AMS 37 51]
theorem scottish_book_147 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hrat : ∃ q : ℚ, (q : ℝ) = a / b) :
    ∃ t > 0, (tri a t, tri b t) ∈ ({(a, 0), (0, b), (a, b)} : Set (ℝ × ℝ)) := by
  sorry

/--
The first corner reached is another corner: there is a first positive time at which the ball is at
a corner, and there it is at `(a, 0)`, `(0, b)` or `(a, b)`, not back at `(0, 0)`. (In the unfolded
model a later visit to `(0, 0)` is possible, so the main statement alone would not exclude a ball
that first returns to its own corner; this variant does. With `a / b = r / s` in lowest terms the
time is `s a`.)
-/
@[category research solved, AMS 37 51]
theorem scottish_book_147.variants.first_corner (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hrat : ∃ q : ℚ, (q : ℝ) = a / b) :
    ∃ t > 0, (tri a t, tri b t) ∈ ({(a, 0), (0, b), (a, b)} : Set (ℝ × ℝ)) ∧
      ∀ u ∈ Set.Ioo 0 t, (tri a u, tri b u) ∉ ({(0, 0), (a, 0), (0, b), (a, b)} : Set (ℝ × ℝ)) := by
  sorry

/--
The converse, not asked in the book: if the ratio of the sides is irrational, the ball never comes
to a corner (not even back to the starting one) at a positive time.
-/
@[category textbook, AMS 37 51]
theorem scottish_book_147.variants.irrational (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hirr : Irrational (a / b)) (t : ℝ) (ht : 0 < t) :
    (tri a t, tri b t) ∉ ({(0, 0), (a, 0), (0, b), (a, b)} : Set (ℝ × ℝ)) := by
  sorry

end ScottishBook147
