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

public import FormalConjecturesForMathlib.Topology.Homogeneous
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Spheres in real inner product spaces are homogeneous

A linear isometric equivalence restricts to a homeomorphism between the spheres of radius `r`
centred at the origin (`LinearIsometryEquiv.sphereHomeomorph`). In a real inner product space any
vector can be moved to any other vector of the same norm by a reflection in a hyperplane
(`exists_linearIsometryEquiv_apply_eq`), so the sphere `sphere (0 : F) r` is a homogeneous space.

## Main statements

* `LinearIsometryEquiv.sphereHomeomorph`: the restriction to spheres centred at `0`.
* `exists_linearIsometryEquiv_apply_eq`: the orthogonal group acts transitively on each sphere.
* `instHomogeneousSpaceSphere`: `sphere (0 : F) r` is a homogeneous space.
-/

@[expose] public section

open Metric

namespace LinearIsometryEquiv

variable {R E F : Type*} [Semiring R] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module R F]

/-- A linear isometric equivalence restricts to a homeomorphism between the spheres of radius `r`
centred at the origin. -/
def sphereHomeomorph (e : E ≃ₗᵢ[R] F) (r : ℝ) : sphere (0 : E) r ≃ₜ sphere (0 : F) r :=
  e.toHomeomorph.subtype fun x ↦ by simp

@[simp]
theorem coe_sphereHomeomorph_apply (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : E) r) :
    (e.sphereHomeomorph r x : F) = e x :=
  rfl

@[simp]
theorem coe_sphereHomeomorph_symm_apply (e : E ≃ₗᵢ[R] F) (r : ℝ) (x : sphere (0 : F) r) :
    ((e.sphereHomeomorph r).symm x : E) = e.symm x :=
  rfl

end LinearIsometryEquiv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In a real inner product space, any two vectors of the same norm differ by a linear isometric
equivalence (a reflection in a hyperplane, or the identity if `v = w`). -/
theorem exists_linearIsometryEquiv_apply_eq {v w : F} (h : ‖v‖ = ‖w‖) :
    ∃ e : F ≃ₗᵢ[ℝ] F, e v = w :=
  ⟨_, Submodule.reflection_sub h⟩

/-- Any point of a sphere centred at the origin of a real inner product space can be moved to any
other point by a homeomorphism of the sphere (the restriction of a reflection). -/
theorem exists_homeomorph_sphere_apply_eq {r : ℝ} (a b : sphere (0 : F) r) :
    ∃ φ : sphere (0 : F) r ≃ₜ sphere (0 : F) r, φ a = b := by
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_apply_eq (v := (a : F)) (w := b)
    (by rw [mem_sphere_zero_iff_norm.1 a.2, mem_sphere_zero_iff_norm.1 b.2])
  exact ⟨e.sphereHomeomorph r, Subtype.ext he⟩

/-- A sphere centred at the origin of a real inner product space is a homogeneous space. -/
instance instHomogeneousSpaceSphere (r : ℝ) : HomogeneousSpace (sphere (0 : F) r) :=
  ⟨exists_homeomorph_sphere_apply_eq⟩
