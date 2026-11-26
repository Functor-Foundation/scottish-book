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
# Scottish Book Problem 129 (W. Nikliborc)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 129.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 222 (no commentary).
- [Di31] P. Dive, *Attraction des ellipsoïdes homogènes et réciproques d'un théorème de Newton*,
  Bull. Soc. Math. France 59 (1931), 128–140.
- [Ni32] W. Nikliborc, *Eine Bemerkung über die Volumpotentiale. I, II*, Math. Z. 35 (1932), 625–631;
  36 (1933), 167–170 (JFM 58.0502.03).
- [KL13] D. Khavinson, E. Lundberg, *A tale of ellipsoids in potential theory*, arXiv:1309.2042.

Modelling choices. A surface "homeomorphic to the surface of the sphere and constituting the boundary
of a solid" is a set `S ⊆ ℝ³` homeomorphic to the unit sphere together with a bounded connected open
set `U` whose frontier is `S` (then `U` is the bounded complementary component of `S`). The shell
`T` between the outer surface `S` (region `U`) and the inner surface `S₁` (region `U₁`, the cavity
`T₁`) is the closed shell `closure U \ U₁`, with unit density (for wild spheres of positive volume
this differs from the open shell; the problem presumably intends surfaces of volume zero). Its Newtonian potential at a point `P`
of the cavity is `∫ M in T, 1 / |PM|`; the integrand is bounded since `P` has positive distance
from `T`. An ellipsoid is the image of the unit sphere under an affine automorphism of `ℝ³`, and two
sets are homothetic if one is the image of the other under a homothety `x ↦ c + r (x - c)`.
-/

@[expose] public section

namespace ScottishBook129

open MeasureTheory Metric

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `S` is a surface homeomorphic to the 2-sphere and `U` is the (bounded) solid it bounds. -/
structure IsSphereRegion (S U : Set E3) : Prop where
  homeomorphic : Nonempty (S ≃ₜ sphere (0 : E3) 1)
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  isConnected : IsConnected U
  frontier_eq : frontier U = S

/-- Newtonian potential at `P` of the homogeneous body `T` of unit density. -/
noncomputable def potential (T : Set E3) (P : E3) : ℝ :=
  ∫ M in T, (dist P M)⁻¹

/-- `S` is (the surface of) an ellipsoid: the image of the unit sphere under an affine automorphism. -/
def IsEllipsoid (S : Set E3) : Prop :=
  ∃ A : E3 ≃ᵃ[ℝ] E3, S = A '' sphere 0 1

/-- The hypothesis of the problem: the shell between `S` (bounding `U`) and `S₁` (bounding the
cavity `U₁`) has constant Newtonian potential in the cavity. -/
def ConstantInCavity (S S₁ U U₁ : Set E3) : Prop :=
  IsSphereRegion S U ∧ IsSphereRegion S₁ U₁ ∧ closure U₁ ⊆ U ∧
    ∃ c : ℝ, ∀ P ∈ U₁, potential (closure U \ U₁) P = c

/--
Let `S` and `S₁` be closed surfaces homeomorphic to the sphere, bounding a shell `T`, and suppose
that the Newtonian potential of `T` is constant in the cavity bounded by `S₁`. Then `S` and `S₁`
are homothetic ellipsoids? (The problem asks for a proof; recorded as the question whether the claim
holds.)

The homothetic and similar cases were settled positively by Dive [Di31] and Nikliborc [Ni32], see
`variants.similar`; [KL13] surveys these characterizations. The 2015 edition has no commentary.
Caveat: the general claim is believed to be false. An independent referee (an AI agent, not an
expert) argued via Hele-Shaw flow (partial balayage) that a non-ellipsoidal smooth outer surface
should admit an inner surface with constant potential in the cavity, and checked a two-dimensional
analogue numerically; the three-dimensional case is not verified and no literature was found.
-/
@[category research open, question, AMS 31]
theorem scottish_book_129 (S S₁ U U₁ : Set E3) (hS : ConstantInCavity S S₁ U U₁) :
    IsEllipsoid S ∧ ∃ (c : E3) (r : ℝ), S₁ = AffineMap.homothety c r '' S := by
  sorry

/--
Dive [Di31] (surfaces homothetic about an interior point) and Nikliborc [Ni32, II] (similar
surfaces, according to the JFM review; the paper itself was not read): if `S₁` is the image of `S`
under a similarity (an isometry followed by a homothety) and the potential of the shell is constant in
the cavity, then the shell is a homogeneous ellipsoidal shell between two ellipsoids similarly placed
with respect to their common centre.
-/
@[category research solved, AMS 31]
theorem scottish_book_129.variants.similar (S S₁ U U₁ : Set E3)
    (hS : ConstantInCavity S S₁ U U₁)
    (hsim : ∃ (f : E3 ≃ᵃⁱ[ℝ] E3) (c : E3) (r : ℝ), S₁ = AffineMap.homothety c r '' (f '' S)) :
    IsEllipsoid S ∧ ∃ (c : E3) (r : ℝ), S₁ = AffineMap.homothety c r '' S := by
  sorry

/-- Sanity check: the unit sphere bounds the unit ball in the sense of `IsSphereRegion`. -/
@[category test, AMS 31]
theorem isSphereRegion_unit : IsSphereRegion (sphere (0 : E3) 1) (ball 0 1) where
  homeomorphic := ⟨Homeomorph.refl _⟩
  isOpen := isOpen_ball
  isBounded := isBounded_ball
  isConnected := (convex_ball _ _).isConnected (nonempty_ball.2 one_pos)
  frontier_eq := frontier_ball _ one_ne_zero

/-- Sanity check: the unit sphere is an ellipsoid. -/
@[category test, AMS 31]
theorem isEllipsoid_unit : IsEllipsoid (sphere (0 : E3) 1) :=
  ⟨AffineEquiv.refl ℝ E3, by simp⟩

end ScottishBook129
