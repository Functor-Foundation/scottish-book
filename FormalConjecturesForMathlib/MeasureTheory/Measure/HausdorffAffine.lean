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

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Hausdorff measure on affine images

For an injective linear map `L : U →ₗ[ℝ] V` from a finite-dimensional inner product space of
dimension `d` and a vector `a : V`, the `d`-dimensional Hausdorff measure of `V` restricted to the
affine image `{a + L x | x ∈ s}` is the push-forward under `x ↦ a + L x` of `L.normDet` times the
`d`-dimensional Hausdorff measure of `U` restricted to `s`. In particular the integral of a
function over a piece of a `d`-dimensional affine subspace reduces to an integral over the
parameter domain. This is the area formula for affine parametrizations; Mathlib has the measure
version for linear maps (`LinearMap.hausdorffMeasure_image`).

## Main statements

* `LinearMap.hausdorffMeasure_image_add`: `μH[d] (a + L '' s) = ‖L‖_det * μH[d] s`.
* `LinearMap.measurableEmbedding_add_of_injective`: an injective affine map from a
  finite-dimensional real normed space is a measurable embedding.
* `LinearMap.restrict_hausdorffMeasure_image_add`: the restricted Hausdorff measure on an affine
  image is a push-forward.
* `LinearMap.setLIntegral_hausdorffMeasure_image_add`: the integral version of the area formula.
* `IsometryEquiv.setLIntegral_image_hausdorffMeasure`: change of variables along an isometric
  equivalence for an integral with respect to a Hausdorff measure, in any dimension `d : ℝ`.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal

namespace LinearMap

section Normed

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

/-- An injective affine map from a finite-dimensional real normed space is a measurable
embedding. -/
theorem measurableEmbedding_add_of_injective {L : U →ₗ[ℝ] V} (hL : Function.Injective L)
    (a : V) : MeasurableEmbedding (fun x ↦ a + L x) := by
  have hc : Topology.IsClosedEmbedding (fun x ↦ a + L x) :=
    (Homeomorph.addLeft a).isClosedEmbedding.comp
      (L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL))
  exact hc.measurableEmbedding

end Normed

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

/-- Area formula for an affine map, measure version. -/
theorem hausdorffMeasure_image_add (L : U →ₗ[ℝ] V) (a : V) (s : Set U) :
    μH[finrank ℝ U] ((fun x ↦ a + L x) '' s) = ENNReal.ofReal L.normDet * μH[finrank ℝ U] s := by
  have h : (fun x ↦ a + L x) '' s = IsometryEquiv.addLeft a '' (L '' s) := by
    rw [Set.image_image]; rfl
  rw [h, IsometryEquiv.hausdorffMeasure_image, L.hausdorffMeasure_image]

/-- Area formula for an injective affine map: the restricted Hausdorff measure on the image is the
push-forward of the scaled restricted Hausdorff measure on the domain. -/
theorem restrict_hausdorffMeasure_image_add {L : U →ₗ[ℝ] V} (hL : Function.Injective L)
    (a : V) (s : Set U) :
    (μH[finrank ℝ U] : Measure V).restrict ((fun x ↦ a + L x) '' s) =
      (ENNReal.ofReal L.normDet • (μH[finrank ℝ U] : Measure U).restrict s).map
        (fun x ↦ a + L x) := by
  have hA := measurableEmbedding_add_of_injective hL a
  ext t ht
  rw [Measure.restrict_apply ht, Measure.map_apply hA.measurable ht, Measure.smul_apply,
    Measure.restrict_apply (hA.measurable ht), inter_comm, ← image_inter_preimage,
    hausdorffMeasure_image_add, inter_comm, smul_eq_mul]

/-- Area formula for an injective affine map, integral version. -/
theorem setLIntegral_hausdorffMeasure_image_add {L : U →ₗ[ℝ] V}
    (hL : Function.Injective L) (a : V) (s : Set U) (f : V → ℝ≥0∞) :
    ∫⁻ y in (fun x ↦ a + L x) '' s, f y ∂(μH[finrank ℝ U] : Measure V) =
      ENNReal.ofReal L.normDet * ∫⁻ x in s, f (a + L x) ∂(μH[finrank ℝ U] : Measure U) := by
  rw [restrict_hausdorffMeasure_image_add hL a s,
    (measurableEmbedding_add_of_injective hL a).lintegral_map, lintegral_smul_measure, smul_eq_mul]

end LinearMap

/-- The integral over an isometric image with respect to a Hausdorff measure. -/
theorem IsometryEquiv.setLIntegral_image_hausdorffMeasure {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (d : ℝ) (s : Set X) (f : Y → ℝ≥0∞) :
    ∫⁻ y in e '' s, f y ∂(μH[d] : Measure Y) = ∫⁻ x in s, f (e x) ∂(μH[d] : Measure X) :=
  ((e.measurePreserving_hausdorffMeasure d).setLIntegral_comp_emb
    e.toHomeomorph.measurableEmbedding f s).symm
