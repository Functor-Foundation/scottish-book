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

public import FormalConjecturesForMathlib.Topology.Algebra.Group.AutomaticContinuity
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The open mapping theorem for Polish groups

A continuous bijective homomorphism between Polish groups is a homeomorphism: its inverse is Borel
by the Lusin–Souslin theorem (`Continuous.measurableEmbedding`), hence continuous by Pettis'
automatic continuity theorem (`AutomaticContinuity.continuous_comp` with `μ = id`).

Mathlib has the open mapping theorem for a σ-compact source group and a Hausdorff Baire target
(`MonoidHom.isOpenMap_of_sigmaCompact`), which does not cover Polish groups that are not
σ-compact, such as `Perm ℕ` with the topology of pointwise convergence.

## Main results

* `MulEquiv.continuous_symm_of_polishSpace`: the inverse of a continuous group isomorphism between
  Polish groups is continuous.
* `MulEquiv.toHomeomorphOfPolishSpace`: such an isomorphism as a homeomorphism.
-/

@[expose] public section

namespace MulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]

/-- **Open mapping theorem for Polish groups.** A continuous bijective homomorphism between Polish
groups has a continuous inverse. -/
theorem continuous_symm_of_polishSpace (f : G ≃* H) (hf : Continuous f) : Continuous f.symm := by
  borelize G H
  have hemb : MeasurableEmbedding f := hf.measurableEmbedding f.injective
  have hsymm : Measurable f.symm := fun s hs ↦ by
    have : f.symm ⁻¹' s = f '' s := (f.toEquiv.image_eq_preimage_symm s).symm
    rw [this]
    exact hemb.measurableSet_image' hs
  exact AutomaticContinuity.continuous_comp (G := H) (H := G) (Y := G) (μ := id)
    f.symm.toMonoidHom f.symm.surjective.denseRange continuous_id
    (fun s hs ↦ hs.baireMeasurableSet)
    (fun g g' ↦ (by fun_prop : Continuous fun x : G ↦ f.symm g * x * f.symm g').measurable.comp
      hsymm)

/-- A continuous group isomorphism between Polish groups, as a homeomorphism. -/
noncomputable def toHomeomorphOfPolishSpace (f : G ≃* H) (hf : Continuous f) : G ≃ₜ H where
  toEquiv := f.toEquiv
  continuous_toFun := hf
  continuous_invFun := f.continuous_symm_of_polishSpace hf

@[simp]
theorem coe_toHomeomorphOfPolishSpace (f : G ≃* H) (hf : Continuous f) :
    ⇑(f.toHomeomorphOfPolishSpace hf) = f :=
  rfl

end MulEquiv
