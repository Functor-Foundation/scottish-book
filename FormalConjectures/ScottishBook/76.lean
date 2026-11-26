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
# Scottish Book Problem 76 (S. Mazur)

*References:*
- [Mau15] R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 76, p. 157
  (there is no commentary).
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 76.
- [Bu49] H. Busemann, *A theorem on convex bodies of the Brunn–Minkowski type*, Proc. Nat. Acad.
  Sci. USA 35 (1949), 27–31 (the origin-symmetric case).
- [Sa24] S. Sakata, *Convexity of the radial sum of a star body and a ball*, Canad. Math. Bull. 67
  (2024), 289–303, which recalls as known that the intersection body of a convex body containing
  the origin is in general not convex.

Neither Busemann nor Sakata mentions the Scottish Book; identifying `V` with the boundary of the
intersection body of `W` with respect to `O` is ours. The counterexample in the proof (a unit cube
with `O` near an edge) is self-contained.
-/

@[expose] public section

open MeasureTheory

namespace ScottishBook76

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A convex body: compact, convex, with nonempty interior. -/
def IsConvexBody (W : Set E3) : Prop := IsCompact W ∧ Convex ℝ W ∧ (interior W).Nonempty

/-- The area of the plane section of `W` through `O` perpendicular to the unit vector `u`, measured
by Mathlib's `μH[2]`, which on a plane in `ℝ³` is `4/π` times the usual area. The factor is a
homothety about `O` and does not affect convexity. The value is finite since the section is a
compact planar set. -/
noncomputable def sectionArea (W : Set E3) (O u : E3) : ℝ :=
  (μH[2] (W ∩ {x | inner ℝ (x - O) u = 0})).toReal

/-- The body bounded by `V`: points `O + t u` (with `u` a unit vector) such that `0 ≤ t` is at most
the area of the section of `W` through `O` perpendicular to `u`. -/
def mazurBody (W : Set E3) (O : E3) : Set E3 :=
  {P | ∃ u : E3, ‖u‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ sectionArea W O u ∧ P = O + t • u}

/--
Given a convex surface `W` in Euclidean 3-space and a point `O` inside it, let `V` be the set of
points `P` such that the length of `OP` equals the area of the plane section of `W` through `O`
perpendicular to `OP`. Is `V` convex?

`V` is a surface; we read the question as convexity of the body it bounds (the intersection body of
`W` with respect to `O`), just as `W` itself is called a convex surface. Read literally, `V` as a
set of points is never convex: with `A(u)` the section area, `A(-u) = A(u)`, so `O ± A(u) u ∈ V`
while their midpoint `O` is not in `V` (`A(u) > 0` as `O` is interior). In general no (see [Sa24];
proved here with a cube); yes when `O` is a centre of symmetry of `W` [Bu49], see
`variants.symmetric`.
-/
@[category research solved, question, AMS 52]
theorem scottish_book_76 :
    ¬ ∀ (W : Set E3) (O : E3), IsConvexBody W → O ∈ interior W → Convex ℝ (mazurBody W O) := by
  sorry

/-- Busemann's theorem: if `W` is symmetric about `O`, the body is convex [Bu49]. -/
@[category research solved, AMS 52]
theorem scottish_book_76.variants.symmetric (W : Set E3) (O : E3) (hW : IsConvexBody W)
    (hO : O ∈ interior W) (hsym : ∀ x ∈ W, 2 • O - x ∈ W) : Convex ℝ (mazurBody W O) := by
  sorry

end ScottishBook76
