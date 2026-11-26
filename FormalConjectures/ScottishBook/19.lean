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
# Scottish Book Problem 19 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 19.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 19.
- [Ry22] D. Ryabogin, *A negative answer to Ulam's Problem 19 from the Scottish Book*, Ann. of
  Math. 195 (2022), 1111–1150, arXiv:2102.01787.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  arXiv:2603.27867, §19.
-/

@[expose] public section

open MeasureTheory

namespace ScottishBook19

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The centroid of a set of finite positive volume. -/
noncomputable def centroid (A : Set E3) : E3 := (volume A).toReal⁻¹ • ∫ x in A, x

/-- A body `K` of relative density `ρ` floats in equilibrium in the position with upward direction
`u` (a unit vector): the plane `⟪x, u⟫ = c` cutting off the submerged part of volume `ρ · vol K`
can be chosen so that the centroid of the submerged part (the centre of buoyancy) lies on the
vertical line through the centroid of `K`. -/
def FloatsInDirection (K : Set E3) (ρ : ℝ) (u : E3) : Prop :=
  ∃ c : ℝ, (volume (K ∩ {x | inner ℝ x u ≤ c})).toReal = ρ * (volume K).toReal ∧
    ∃ s : ℝ, centroid (K ∩ {x | inner ℝ x u ≤ c}) - centroid K = s • u

/--
Is a solid of uniform density which floats in water in every position a sphere?

No: Ryabogin [Ry22] constructs a strictly convex body of revolution of density `1/2` that is not a
ball and floats in equilibrium in every direction (positive answers are known for symmetric convex
bodies, see [DSZ26]).
A body is a convex body (compact, convex, with interior points); "floats in every position" means
equilibrium in every direction (Dupin's condition), for one density `0 < ρ < 1`.
-/
@[category research solved, question, AMS 52 70]
theorem scottish_book_19 :
    ¬ ∀ (K : Set E3) (ρ : ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty → 0 < ρ → ρ < 1 →
      (∀ u : E3, ‖u‖ = 1 → FloatsInDirection K ρ u) → ∃ (a : E3) (r : ℝ), K = Metric.closedBall a r := by
  sorry

end ScottishBook19
