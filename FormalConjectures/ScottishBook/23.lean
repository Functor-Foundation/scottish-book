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
# Scottish Book Problem 23 (Schauder)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 23 (p. 95, no
  commentary).
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 23,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).

The problem recalls a theorem of Radó (and von Neumann): a continuous saddle function on a convex
plane region whose boundary curve satisfies the triangle condition with a constant `Δ` satisfies a
Lipschitz condition with the same constant. Problem A asks what can be said if the boundary curve
is merely continuous, "for example, is a Lipschitz condition satisfied in every closed domain
contained entirely in the interior" of the region? Problem B asks for analogues in more than two
variables; it is not a yes-or-no question and is not stated here.

Modelling choices. The plane is `EuclideanSpace ℝ (Fin 2)`. "Monotonic" (in the sense of
Lebesgue) is read in the strongest way: on *every* nonempty open subset `U` of the region (not
only on connected ones, and also when the closure of `U` meets the boundary of the region) the
function assumes its maximum and minimum over the closure of `U` at points of the boundary of
`U`. A stronger hypothesis makes the negative answer below stronger.
-/

@[expose] public section

namespace ScottishBook23

open Metric

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- `h` is monotonic in `C` (in the sense of Lebesgue): on every nonempty open subset `U` of `C`
it assumes its maximum and its minimum over the closure of `U` on the boundary of `U`. -/
def IsMonotonic (h : E2 → ℝ) (C : Set E2) : Prop :=
  ∀ U : Set E2, IsOpen U → U.Nonempty → U ⊆ C →
    (∃ p ∈ frontier U, ∀ q ∈ closure U, h q ≤ h p) ∧
      ∃ p ∈ frontier U, ∀ q ∈ closure U, h p ≤ h q

/-- `f` is a saddle function in `C`: after subtracting an arbitrary linear function it is
monotonic. -/
def IsSaddle (f : E2 → ℝ) (C : Set E2) : Prop :=
  ∀ a b : ℝ, IsMonotonic (fun p ↦ f p - (a * p 0 + b * p 1)) C

/--
Problem A, the example question: if `f` is a continuous saddle function on a convex plane region
and its boundary curve is merely continuous, does `f` satisfy a Lipschitz condition in every
closed domain contained in the interior of the region?

Not necessarily. The function `f(x, y) = √|x|` on the unit disc is continuous on the whole plane
and is a saddle function (after subtracting a linear function it is affine on every vertical
line, so a maximum or minimum over the closure of an open set can be moved along a vertical line
to the boundary of that set), but it satisfies no Lipschitz condition on the closed disc of radius
`1 / 2`. Proved in `Funktor/Open/P23/Main.lean`; not reviewed by a human. The example is
elementary (a cylinder over a non-Lipschitz curve); we know of no published reference to this
problem.
-/
@[category research solved, question, AMS 26 49]
theorem scottish_book_23.parts.a :
    ∃ (C : Set E2) (f : E2 → ℝ), IsOpen C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧ Continuous f ∧
      IsSaddle f C ∧ ∃ (x : E2) (r : ℝ), 0 < r ∧ closedBall x r ⊆ C ∧
        ¬ ∃ L : NNReal, LipschitzOnWith L f (closedBall x r) := by
  sorry

end ScottishBook23
