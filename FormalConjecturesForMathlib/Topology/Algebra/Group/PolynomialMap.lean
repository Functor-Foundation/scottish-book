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

public import FormalConjecturesForMathlib.GroupTheory.PolynomialMap
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Sequences

/-!
# Automatic continuity of polynomial maps between groups

A map `φ : G → H` between groups is *polynomial of degree at most `d`* (Leibman) if it becomes
trivial after `d + 1` applications of the difference operators `D_h φ = fun x ↦ (φ x)⁻¹ * φ (x * h)`
(`Group.IsPolynomialMapOfDegreeLE`, defined in
`FormalConjecturesForMathlib/GroupTheory/PolynomialMap.lean`).

We prove that a polynomial map from a first-countable Baire topological group to an arbitrary
topological group is continuous as soon as its restriction to some comeagre set is continuous.
No separability or metrisability of the target is needed. By Leibman's theorem this applies to
pointwise products of finitely many homomorphisms with values in a nilpotent subgroup.

## Main statements

* `MonoidHom.isPolynomialMapOfDegreeLE_one`: homomorphisms have degree at most `1`.
* `Group.IsPolynomialMapOfDegreeLE.continuous_of_continuousOn_residual`: the continuity theorem,
  by induction on the degree. The inductive step is
  `continuous_of_continuousOn_residual_of_forall_continuous_inv_mul` (a map continuous on a
  comeagre set with continuous differences is continuous, by a sequential argument), with
  `preimage_mul_right_mem_residual` and `preimage_mul_left_mem_residual` (translates of comeagre
  sets are comeagre).
* `MonoidHom.continuous_of_continuousOn_residual`: the case of homomorphisms.
* `MonoidHom.continuous_prod_ofFn_of_continuousOn_residual`: the case of a pointwise product of
  finitely many homomorphisms with values in a nilpotent subgroup.

## References

* A. Leibman, *Polynomial mappings of groups*, Israel J. Math. 129 (2002), 29–60.
* C. Rosendal, *Continuity of measurable cocycles*, arXiv:2502.01581 (the case of Baire measurable
  polynomial maps between Polish groups).
-/

@[expose] public section

open Filter Topology Set

/-- A group homomorphism is a polynomial map of degree at most `1`. -/
theorem MonoidHom.isPolynomialMapOfDegreeLE_one {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Group.IsPolynomialMapOfDegreeLE 1 f := by
  intro h x y
  simp

section Residual

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The preimage of a comeagre set under a right translation is comeagre. -/
theorem preimage_mul_right_mem_residual {C : Set G} (hC : C ∈ residual G) (a : G) :
    (fun g => g * a) ⁻¹' C ∈ residual G :=
  (Homeomorph.mulRight a).residual_map_eq.le hC

/-- The preimage of a comeagre set under a left translation is comeagre. -/
theorem preimage_mul_left_mem_residual {C : Set G} (hC : C ∈ residual G) (a : G) :
    (fun g => a * g) ⁻¹' C ∈ residual G :=
  (Homeomorph.mulLeft a).residual_map_eq.le hC

variable [BaireSpace G] [FirstCountableTopology G] {H : Type*} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]

/-- A map `φ` from a first-countable Baire topological group to a topological group is continuous
if it is continuous on some comeagre set and all its differences `x ↦ (φ x)⁻¹ * φ (x * h)` are
continuous. -/
theorem continuous_of_continuousOn_residual_of_forall_continuous_inv_mul {φ : G → H} {C : Set G}
    (hC : C ∈ residual G) (hcont : ContinuousOn φ C)
    (hD : ∀ h, Continuous fun x => (φ x)⁻¹ * φ (x * h)) : Continuous φ := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  -- translate the sequence and its limit into `C`
  have hall : (fun g => p * g) ⁻¹' C ∩ ⋂ k, (fun g => u k * g) ⁻¹' C ∈ residual G :=
    inter_mem (preimage_mul_left_mem_residual hC p)
      (countable_iInter_mem.mpr fun k => preimage_mul_left_mem_residual hC (u k))
  obtain ⟨g, hg1, hg2⟩ := (dense_of_mem_residual hall).nonempty
  have hg2 : ∀ k, u k * g ∈ C := fun k => Set.mem_iInter.mp hg2 k
  have hv : Tendsto (fun k => u k * g) atTop (𝓝 (p * g)) := hu.mul_const g
  have h1 : Tendsto (fun k => φ (u k * g)) atTop (𝓝 (φ (p * g))) :=
    (hcont (p * g) hg1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall hg2⟩)
  have h2 : Tendsto (fun k => (φ (u k * g))⁻¹ * φ (u k * g * g⁻¹)) atTop
      (𝓝 ((φ (p * g))⁻¹ * φ (p * g * g⁻¹))) :=
    ((hD g⁻¹).tendsto (p * g)).comp hv
  simpa [Function.comp_def] using h1.mul h2

end Residual

namespace Group.IsPolynomialMapOfDegreeLE

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
  [FirstCountableTopology G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A polynomial map from a first-countable Baire topological group to any topological group is
continuous if its restriction to some comeagre set is continuous. -/
theorem continuous_of_continuousOn_residual {d : ℕ} {φ : G → H}
    (hφ : IsPolynomialMapOfDegreeLE d φ) {C : Set G} (hC : C ∈ residual G)
    (hcont : ContinuousOn φ C) : Continuous φ := by
  induction d generalizing φ C with
  | zero =>
    have : φ = fun _ => φ 1 := funext fun x => hφ x 1
    rw [this]
    exact continuous_const
  | succ d ih =>
    refine continuous_of_continuousOn_residual_of_forall_continuous_inv_mul hC hcont fun h => ?_
    refine ih (hφ h) (inter_mem hC (preimage_mul_right_mem_residual hC h)) ?_
    refine ((hcont.mono inter_subset_left).inv).mul ?_
    exact hcont.comp (continuous_mul_const h).continuousOn fun x hx => hx.2

end Group.IsPolynomialMapOfDegreeLE

/-- A group homomorphism from a first-countable Baire topological group to any topological group
is continuous if its restriction to some comeagre set is continuous. -/
theorem MonoidHom.continuous_of_continuousOn_residual {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] [FirstCountableTopology G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : G →* H) {C : Set G} (hC : C ∈ residual G)
    (hcont : ContinuousOn f C) : Continuous f :=
  f.isPolynomialMapOfDegreeLE_one.continuous_of_continuousOn_residual hC hcont

/-- A pointwise product of finitely many homomorphisms from a first-countable Baire topological
group to any topological group, with values in a nilpotent subgroup `Γ`, is continuous if its
restriction to some comeagre set is continuous. -/
theorem MonoidHom.continuous_prod_ofFn_of_continuousOn_residual {G K : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] [FirstCountableTopology G] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] (Γ : Subgroup K) [Group.IsNilpotent Γ] {n : ℕ}
    (U : Fin n → G →* K) (hU : ∀ i x, U i x ∈ Γ) {C : Set G} (hC : C ∈ residual G)
    (hcont : ContinuousOn (fun x => (List.ofFn fun i => U i x).prod) C) :
    Continuous fun x => (List.ofFn fun i => U i x).prod :=
  (MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_of_mem Γ U hU).continuous_of_continuousOn_residual
    hC hcont
