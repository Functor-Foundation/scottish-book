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
import Funktor.P149.Finite

/-!
# Scottish Book entry 149: the statement is false

Proof of `ScottishBook149.scottish_book_149.variants.false_as_stated`, our counterexample to
Nikliborc's theorem as recorded in the Book. `K₂` is the box `[-1, 1]² × [-1/2, 0]`, `K₁` the box
with the pyramid of height `7/24` over its top face, and `Q = (0, 0, -1/2)`.

* `Funktor/P149/Planar.lean`: with both faces parametrized over the triangle
  `|p₁| ≤ p₀ ≤ 1`, the slanted face (area factor `25/24`) carries at most the integral of `1 / r`
  of the flat face. The central projection from `(0, 0, -2)` maps the triangle onto itself, and
  after this change of variables the inequality holds pointwise (a polynomial inequality of
  degree six with positive Bernstein coefficients).
* `Funktor/P149/Faces.lean`: faces as affine images, area factors via Gram determinants.
* `Funktor/P149/Pieces.lean`: four symmetries fixing `Q`; the pyramid surface is covered by four
  slanted faces, the flat face contains four disjoint quarters.
* `Funktor/P149/Solid.lean`: the bodies are convex bodies, `Q` lies on both boundaries, the
  boundary of `K₁` off the pyramid lies in the boundary of `K₂` and misses the top face, hence
  `V₁(Q) ≤ V₂(Q)`.
* `Funktor/P149/Finite.lean`: the counterexample is not degenerate: `0 < V₁(Q)` and
  `V₂(Q) < ∞` (`Funktor.P149.potential_nondegenerate`).
-/

open ScottishBook149

namespace Funktor.ScottishBook149

/-- Scottish Book entry 149 as stated is false. -/
theorem scottish_book_149_false_as_stated :
    ¬ ∀ (K₁ K₂ : Set E3), IsConvexBody K₁ → IsConvexBody K₂ → K₂ ⊆ K₁ → K₂ ≠ K₁ →
      ∀ Q : E3, Q ∈ frontier K₁ → Q ∈ frontier K₂ → potential K₂ Q < potential K₁ Q :=
  Funktor.P149.not_scottish_book_149

example : type_of% scottish_book_149_false_as_stated =
    type_of% _root_.ScottishBook149.scottish_book_149.variants.false_as_stated := rfl

end Funktor.ScottishBook149
