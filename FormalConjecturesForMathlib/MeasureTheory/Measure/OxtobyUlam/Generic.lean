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

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Hyperplanes in a generic direction are null

For a finite measure `m` on `Fin n → ℝ` without atoms, almost every `w` (for Lebesgue measure) has
the property that every affine hyperplane `{x | w ⬝ᵥ x = t}` is `m`-null. Used for an Oxtoby–Ulam
type theorem (`OxtobyUlam.exists_homeomorph_equiv_volume`).

Proof: if `m {w ⬝ᵥ x = t} > 0`, the product `m ⊗ m` charges `{(x, x') | w ⬝ᵥ (x - x') = 0}`;
integrating this over `w` and using Tonelli, the integrand on pairs is the Lebesgue measure of a
linear hyperplane (for `x ≠ x'`), hence zero, and the diagonal is `m ⊗ m`-null because `m` has no
atoms.

## Main statements

* `OxtobyUlam.measurableSet_dotProduct_sub_eq_zero`: the set `{(w, x, x') | w ⬝ᵥ (x - x') = 0}` is
  measurable.
* `OxtobyUlam.ae_prod_dotProduct_sub_eq_zero`: for almost every `w`, the pairs with
  `w ⬝ᵥ (x - x') = 0` are `m ⊗ m`-null.
* `OxtobyUlam.measure_dotProduct_eq_eq_zero_of_prod`: this makes every hyperplane
  `{x | w ⬝ᵥ x = t}` `m`-null.
* `OxtobyUlam.ae_hyperplane_null`: the conclusion.
-/

@[expose] public section

open MeasureTheory Measure

namespace OxtobyUlam

variable {n : ℕ}

/-- The hyperplane `{w | w ⬝ᵥ v = 0}` is Lebesgue-null for `v ≠ 0`. -/
theorem volume_dotProduct_eq_zero {v : Fin n → ℝ} (hv : v ≠ 0) :
    (volume : Measure (Fin n → ℝ)) {w | w ⬝ᵥ v = 0} = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w ⬝ᵥ v
      map_add' := fun a b ↦ add_dotProduct a b v
      map_smul' := fun c a ↦ by simp [smul_dotProduct] }
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : v ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    have h0 : v ⬝ᵥ v = 0 := this
    exact hv (dotProduct_self_eq_zero.1 h0)
  have := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) (LinearMap.ker f) hne
  convert this using 2
  ext w
  simp [f]

/-- For a measure without atoms the diagonal is null for the product measure. -/
theorem prod_diagonal_eq_zero (m : Measure (Fin n → ℝ)) [SFinite m] [NullSingletonClass m] :
    (m.prod m) {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have : ∀ x : Fin n → ℝ, m (Prod.mk x ⁻¹' {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 = p.2}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [this, measure_singleton]
  simp

/-- The set of triples `(w, x, x')` with `w ⬝ᵥ (x - x') = 0` is measurable (it is closed). -/
theorem measurableSet_dotProduct_sub_eq_zero :
    MeasurableSet {q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) | q.1 ⬝ᵥ (q.2.1 - q.2.2) = 0} := by
  apply IsClosed.measurableSet
  refine isClosed_eq ?_ continuous_const
  simp only [dotProduct]
  fun_prop

/-- For an s-finite measure `m` without atoms, for Lebesgue-almost every `w`, the set of pairs
`(x, x')` with `w ⬝ᵥ (x - x') = 0` is `m ⊗ m`-null (Tonelli, `volume_dotProduct_eq_zero` off the
diagonal and `prod_diagonal_eq_zero` on it). -/
theorem ae_prod_dotProduct_sub_eq_zero (m : Measure (Fin n → ℝ)) [SFinite m]
    [NullSingletonClass m] :
    ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
      (m.prod m) {p : (Fin n → ℝ) × (Fin n → ℝ) | w ⬝ᵥ (p.1 - p.2) = 0} = 0 := by
  set E : Set ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
    {q | q.1 ⬝ᵥ (q.2.1 - q.2.2) = 0}
  have hE : MeasurableSet E := measurableSet_dotProduct_sub_eq_zero
  have hae : (fun p ↦ (volume : Measure (Fin n → ℝ))
      {w | w ⬝ᵥ (p.1 - p.2) = 0}) =ᵐ[m.prod m] 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (prod_diagonal_eq_zero m)
    show p.1 = p.2
    by_contra hne
    exact hp (volume_dotProduct_eq_zero (sub_ne_zero.2 hne))
  have htot : ∫⁻ w, (m.prod m) (Prod.mk w ⁻¹' E) ∂(volume : Measure (Fin n → ℝ)) = 0 := by
    rw [← Measure.prod_apply hE, Measure.prod_apply_symm hE]
    exact (lintegral_congr_ae hae).trans (by simp)
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hE)).1 htot

/-- If the pairs `(x, x')` with `w ⬝ᵥ (x - x') = 0` are `m ⊗ m`-null, then every affine hyperplane
`{x | w ⬝ᵥ x = t}` is `m`-null. -/
theorem measure_dotProduct_eq_eq_zero_of_prod (m : Measure (Fin n → ℝ)) [SFinite m]
    {w : Fin n → ℝ}
    (hw : (m.prod m) {p : (Fin n → ℝ) × (Fin n → ℝ) | w ⬝ᵥ (p.1 - p.2) = 0} = 0) (t : ℝ) :
    m {x | w ⬝ᵥ x = t} = 0 := by
  have hsub : {x | w ⬝ᵥ x = t} ×ˢ {x | w ⬝ᵥ x = t} ⊆
      {p : (Fin n → ℝ) × (Fin n → ℝ) | w ⬝ᵥ (p.1 - p.2) = 0} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change w ⬝ᵥ x = t at hx
    change w ⬝ᵥ y = t at hy
    simp [dotProduct_sub, hx, hy]
  have h0 := measure_mono_null hsub hw
  rw [Measure.prod_prod] at h0
  exact mul_self_eq_zero.1 h0

/-- **Generic directions.** For a finite measure without atoms, for Lebesgue-almost every `w`, every
hyperplane `{x | w ⬝ᵥ x = t}` is null. -/
theorem ae_hyperplane_null (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] [NullSingletonClass m] :
    ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)), ∀ t : ℝ, m {x | w ⬝ᵥ x = t} = 0 := by
  filter_upwards [ae_prod_dotProduct_sub_eq_zero m] with w hw t
  exact measure_dotProduct_eq_eq_zero_of_prod m hw t

end OxtobyUlam
