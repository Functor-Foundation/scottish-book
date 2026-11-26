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

public import FormalConjecturesForMathlib.GroupTheory.InvariantMean
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# The isometry group of the Euclidean plane is amenable

The group of all isometries of a two-dimensional real inner product space, as a discrete group,
has a left-invariant mean. It is solvable: the linear part `f ↦ (x ↦ f x - f 0)` (Mazur–Ulam) has
the commutative group of translations as kernel, and the determinant on the orthogonal group has
the commutative group of rotations as kernel. (In dimension `≥ 3` the isometry group contains free
subgroups and is not amenable as a discrete group.)

## Main statements

* `IsometryEquiv.linearPartHom`: the linear part as a group hom.
* `LinearIsometryEquiv.nonempty_leftInvariantMean_of_finrank_eq_two`.
* `IsometryEquiv.nonempty_leftInvariantMean_of_finrank_eq_two`.
-/

@[expose] public section

open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace IsometryEquiv

/-- The linear part `x ↦ f x - f 0` of an isometry of a real normed space, as a group hom. -/
noncomputable def linearPartHom : (V ≃ᵢ V) →* (V ≃ₗᵢ[ℝ] V) where
  toFun f := f.toRealLinearIsometryEquiv
  map_one' := by ext x; simp
  map_mul' f g := by
    ext x
    have := _root_.map_sub f.toRealLinearIsometryEquiv (g x) (g 0)
    simp only [toRealLinearIsometryEquiv_apply] at this
    simp only [toRealLinearIsometryEquiv_apply, mul_apply, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, this]
    abel

theorem linearPartHom_apply (f : V ≃ᵢ V) (x : V) : linearPartHom f x = f x - f 0 := by
  simp [linearPartHom]

theorem linearPartHom_surjective : Function.Surjective (linearPartHom (V := V)) := fun A ↦
  ⟨A.toIsometryEquiv, by ext x; simp [linearPartHom_apply]⟩

theorem eq_add_of_mem_ker_linearPartHom {f : V ≃ᵢ V} (hf : f ∈ (linearPartHom (V := V)).ker)
    (x : V) : f x = x + f 0 := by
  have := congrArg (fun e : V ≃ₗᵢ[ℝ] V ↦ e x) (MonoidHom.mem_ker.mp hf)
  simp only [linearPartHom_apply, LinearIsometryEquiv.coe_one, id_eq] at this
  exact eq_add_of_sub_eq this

/-- Translations commute. -/
theorem ker_linearPartHom_comm (a b : (linearPartHom (V := V)).ker) : a * b = b * a := by
  ext x
  change (a : V ≃ᵢ V) ((b : V ≃ᵢ V) x) = (b : V ≃ᵢ V) ((a : V ≃ᵢ V) x)
  rw [eq_add_of_mem_ker_linearPartHom a.2 ((b : V ≃ᵢ V) x), eq_add_of_mem_ker_linearPartHom b.2 x,
    eq_add_of_mem_ker_linearPartHom b.2 ((a : V ≃ᵢ V) x), eq_add_of_mem_ker_linearPartHom a.2 x]
  abel

end IsometryEquiv

namespace LinearIsometryEquiv

/-- The determinant of a linear isometry, as a group hom to `ℝˣ`. -/
noncomputable def detHom : (V ≃ₗᵢ[ℝ] V) →* ℝˣ :=
  LinearEquiv.det.comp
    { toFun := LinearIsometryEquiv.toLinearEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

variable [Fact (finrank ℝ V = 2)]

/-- In the plane, linear isometries of determinant one (rotations) commute. -/
theorem ker_detHom_comm (a b : (detHom (V := V)).ker) : a * b = b * a := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ V = 2)
  let o : Orientation ℝ V (Fin 2) :=
    (Module.finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have rot : ∀ e : (detHom (V := V)).ker, ∃ θ, (e : V ≃ₗᵢ[ℝ] V) = o.rotation θ := by
    intro e
    refine o.exists_linearIsometryEquiv_eq_of_det_pos ?_
    have := congrArg (fun u : ℝˣ ↦ (u : ℝ)) (MonoidHom.mem_ker.mp e.2)
    simp only [detHom, MonoidHom.coe_comp, Function.comp_apply, LinearEquiv.coe_det,
      Units.val_one] at this
    have h : LinearMap.det ((e : V ≃ₗᵢ[ℝ] V).toLinearEquiv : V →ₗ[ℝ] V) = 1 := this
    rw [h]
    exact one_pos
  obtain ⟨θ₁, h₁⟩ := rot a
  obtain ⟨θ₂, h₂⟩ := rot b
  ext1
  simp only [Subgroup.coe_mul, h₁, h₂, LinearIsometryEquiv.mul_def, Orientation.rotation_trans,
    add_comm]

/-- The orthogonal group of the plane is amenable (as a discrete group). -/
theorem nonempty_leftInvariantMean_of_finrank_eq_two :
    Nonempty (LeftInvariantMean (V ≃ₗᵢ[ℝ] V)) :=
  LeftInvariantMean.nonempty_of_monoidHom_range detHom
    (LeftInvariantMean.nonempty_of_comm ker_detHom_comm)
    (LeftInvariantMean.nonempty_of_comm fun a b ↦ Subtype.ext (mul_comm (a : ℝˣ) b))

end LinearIsometryEquiv

namespace IsometryEquiv

/-- **The isometry group of the plane is amenable** (as a discrete group). -/
theorem nonempty_leftInvariantMean_of_finrank_eq_two [Fact (finrank ℝ V = 2)] :
    Nonempty (LeftInvariantMean (V ≃ᵢ V)) :=
  LeftInvariantMean.nonempty_of_monoidHom linearPartHom linearPartHom_surjective
    (LeftInvariantMean.nonempty_of_comm ker_linearPartHom_comm)
    LinearIsometryEquiv.nonempty_leftInvariantMean_of_finrank_eq_two

end IsometryEquiv
