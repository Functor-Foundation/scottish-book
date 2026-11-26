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
import Funktor.P53.Area

/-!
# Scottish Book Problem 53: Mazur's addendum

Proof of `ScottishBook53.scottish_book_53`: there is a continuous surface `z = F (x, y)` over the
unit square whose graph has Banach's short-arc property but infinite Lebesgue area.

The Book states the example without a construction. The construction here is our own:
`F (x, y) = ∑ₖ 2⁻ᵏ · tent k y · saw (8 · 4ᵏ · x)`, saw teeth of amplitude `2⁻ᵏ / 2` and `8 · 4ᵏ`
periods in the horizontal strip `2⁻⁽ᵏ⁺¹⁾ < y < 2⁻ᵏ` (`Funktor.P53.Construction`).
* Short arcs (`Funktor.P53.ShortArcs`): high points are joined by straight segments (there `F` is a
  finite sum of Lipschitz terms); low points descend to the bottom edge along vertical lines on
  which `F = 0`, and are joined along the bottom edge.
* Infinite area (`Funktor.P53.Area`): for a Lipschitz `φ` uniformly within `2⁻ᴺ / 16` of `F`,
  Rademacher's theorem, Tonelli and the fundamental theorem of calculus for absolutely continuous
  functions bound the area of the graph of `φ` below by the horizontal variation, at least `N / 2`.
-/

open Set MeasureTheory ScottishBook53

namespace Funktor.ScottishBook53

/-- **Scottish Book Problem 53** (Mazur's addendum): some continuous surface `z = f(x, y)` over the
unit square has Banach's short-arc property but infinite Lebesgue area. -/
theorem scottish_book_53 :
    ¬ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContinuousOn f unitSquare →
      ShortArcs (graphPt f '' unitSquare) → lebesgueGraphArea unitSquare f < ⊤ := by
  intro h
  have := h F continuous_F.continuousOn shortArcs_F
  rw [lebesgueGraphArea_F] at this
  exact lt_irrefl _ this

example : type_of% Funktor.ScottishBook53.scottish_book_53 =
    type_of% _root_.ScottishBook53.scottish_book_53 := rfl

end Funktor.ScottishBook53
