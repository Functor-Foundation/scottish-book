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
# Scottish Book Entry 149 (W. Nikliborc, theorem)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 149 (a theorem, no
  question; the definition of `V_k` is garbled in the scan).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 249–250 (readable
  statement; no commentary).
-/

@[expose] public section

namespace ScottishBook149

open MeasureTheory

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A convex body: compact, convex, with nonempty interior. -/
def IsConvexBody (K : Set E3) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The potential at `P` of the boundary surface of `K` with unit surface density,
`V(P) = ∫_{∂K} dM / |PM|`. The surface measure is the two-dimensional Hausdorff measure `μH[2]`,
a constant multiple of surface area; the constant does not affect comparisons of potentials. -/
noncomputable def potential (K : Set E3) (P : E3) : ENNReal :=
  ∫⁻ M in frontier K, ENNReal.ofReal (1 / dist P M) ∂(μH[2] : Measure E3)

/--
Let `S₁`, `S₂` be closed convex surfaces tangent at a point `Q`, with `S₂` contained in the region
bounded by `S₁`, and let `V_k(P) = ∫_{S_k} dM / r_{PM}`. Then `V₁(Q) > V₂(Q)`.

Nikliborc's theorem as recorded in the Book; we have not seen its proof. The surfaces are the
boundaries of convex bodies `K₂ ⊆ K₁`; "tangent at `Q`" is read as `Q` lying on both boundaries, and
`K₂ ≠ K₁` is assumed (otherwise the potentials coincide).

Warning (our finding): this statement is false; a polyhedral counterexample is proved in
`variants.false_as_stated`. A second example, checked numerically only: let `K₂` be the lower
closed half of the unit ball, `Q = (0, 0, -1)`, and
`K₁ = convexHull ℝ (K₂ ∪ {(0, 0, 3/10)})`, the half-ball with a low cone over its flat face. The
lower hemisphere is common to both boundaries; the integral of `1 / r` over the cone (about `2.511`)
is smaller than over the flat disc (about `2.603`), so `V₁(Q) < V₂(Q)`. Numerically (not
formalized), smooth strictly convex surfaces touching only at `Q` behave in the same way.
-/
@[category research solved, AMS 31 52]
theorem scottish_book_149 (K₁ K₂ : Set E3) (h₁ : IsConvexBody K₁) (h₂ : IsConvexBody K₂)
    (hsub : K₂ ⊆ K₁) (hne : K₂ ≠ K₁) (Q : E3) (hQ₁ : Q ∈ frontier K₁) (hQ₂ : Q ∈ frontier K₂) :
    potential K₂ Q < potential K₁ Q := by
  sorry

/--
Entry 149 as stated is false. We found this counterexample independently and did not search the
literature for it; Nikliborc may have intended further hypotheses.

Let `K₂ = [-1, 1]² × [-1/2, 0]`, let `Q = (0, 0, -1/2)` be the centre of its bottom face, and let
`K₁` be `K₂` together with the pyramid of height `7/24` over its top face. Both are convex bodies,
`K₂ ⊊ K₁`, and `Q` lies on both boundaries, yet `V₁(Q) ≤ V₂(Q)`: the four slanted faces of the
pyramid carry a smaller integral of `1 / r` than the flat face they replace, because they lie
farther from `Q` while their area exceeds that of the flat face only by the factor `25/24`.
-/
@[category research solved, AMS 31 52]
theorem scottish_book_149.variants.false_as_stated :
    ¬ ∀ (K₁ K₂ : Set E3), IsConvexBody K₁ → IsConvexBody K₂ → K₂ ⊆ K₁ → K₂ ≠ K₁ →
      ∀ Q : E3, Q ∈ frontier K₁ → Q ∈ frontier K₂ → potential K₂ Q < potential K₁ Q := by
  sorry

end ScottishBook149
