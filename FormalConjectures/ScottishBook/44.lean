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
# Scottish Book Problem 44 (Steinhaus)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 44.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 44 and its
  addendum dated July 30, 1935, reporting that Banach solved the problem without continuity.
-/

@[expose] public section

namespace ScottishBook44

/-- The graph of `f`, a surface `z = f(x, y)` in `ℝ³`. -/
def graph (f : ℝ → ℝ → ℝ) : Set (ℝ × ℝ × ℝ) := {p | p.2.2 = f p.1 p.2.1}

/-- The straight line through `p` with direction `v`. -/
def line (p v : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) := Set.range fun t : ℝ ↦ p + t • v

/-- The straight lines through `p` contained in the graph of `f`. -/
def linesThrough (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Set (Set (ℝ × ℝ × ℝ)) :=
  {L | ∃ v ≠ 0, L = line p v ∧ L ⊆ graph f}

/-- `f` is a hyperbolic paraboloid: a quadratic polynomial with indefinite nondegenerate
quadratic part. -/
def IsHyperbolicParaboloid (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d e g : ℝ, 0 < b ^ 2 - 4 * a * c ∧
    ∀ x y, f x y = a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + g

/-- `f` is affine: its graph is a plane. -/
def IsPlane (f : ℝ → ℝ → ℝ) : Prop := ∃ d e g : ℝ, ∀ x y, f x y = d * x + e * y + g

/--
A function `z = f(x, y)` represents a surface such that through every point of it there are two
straight lines contained in the surface. Prove that the surface is a hyperbolic paraboloid; the
same without assuming continuity of `f`.

Banach solved it affirmatively, also without continuity (addendum, July 30, 1935). Read
literally, the statement also admits planes (they contain infinitely many lines through each
point), so the main statement concludes "plane or hyperbolic paraboloid"; the variant
`exactly_two` is the reading with exactly two lines. No continuity is assumed.
-/
@[category research solved, AMS 51 53]
theorem scottish_book_44 (f : ℝ → ℝ → ℝ)
    (h : ∀ p ∈ graph f, 2 ≤ (linesThrough f p).encard) :
    IsPlane f ∨ IsHyperbolicParaboloid f := by
  sorry

/-- With exactly two lines through every point, the surface is a hyperbolic paraboloid. -/
@[category research solved, AMS 51 53]
theorem scottish_book_44.variants.exactly_two (f : ℝ → ℝ → ℝ)
    (h : ∀ p ∈ graph f, (linesThrough f p).encard = 2) :
    IsHyperbolicParaboloid f := by
  sorry

/-- Both directions: the graph has exactly two lines through every point if and only if it is a
hyperbolic paraboloid. The direction "only if" is `exactly_two`; the direction "if" is not asked
in the book and is classical (a hyperbolic paraboloid is a doubly ruled surface, with exactly
one line of each ruling through every point: writing its quadratic part as a product of two
independent linear forms, the two lines through a point project onto the kernels of the two
forms). -/
@[category research solved, AMS 51 53]
theorem scottish_book_44.variants.exactly_two_iff (f : ℝ → ℝ → ℝ) :
    (∀ p ∈ graph f, (linesThrough f p).encard = 2) ↔ IsHyperbolicParaboloid f := by
  sorry

end ScottishBook44
