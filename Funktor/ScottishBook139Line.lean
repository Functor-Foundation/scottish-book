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
import FormalConjectures.ScottishBook.«139»
import FormalConjecturesForMathlib.MeasureTheory.Measure.Straighten

/-!
# Scottish Book Problem 139, the one-dimensional case: proof

With a Gaussian `γ` (equivalent to Lebesgue measure) let `ν = ∑ₖ 2^{-(k+1)} γ ∘ f^{k+1}`, a finite
measure without atoms (`f` is a measurable embedding by Lusin–Souslin). For `ρ = ν + λ`,
`ρ(M) = 0` implies `ρ(f(M)) = 0`; the straightening homeomorphism `h` carries `ρ` to `λ`, so
`h ∘ f ∘ h⁻¹` maps Lebesgue null sets to Lebesgue null sets.
-/

namespace Funktor.ScottishBook139Line

open MeasureTheory Set

open ProbabilityTheory
open scoped ENNReal

theorem scottish_book_139_line : type_of% ScottishBook139.scottish_book_139.variants.line := by
  intro f hf hinj
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  have hγv : γ ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hvγ : volume ≪ γ := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hemb : ∀ k, MeasurableEmbedding (f^[k]) :=
    fun k ↦ (hf.iterate k).measurableEmbedding (hinj.iterate k)
  set ν : Measure ℝ := Measure.sum fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • γ.comap (f^[k + 1])
    with hν
  have hνapp : ∀ S, MeasurableSet S →
      ν S = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * γ (f^[k + 1] '' S) := by
    intro S hS
    rw [hν, Measure.sum_apply _ hS]
    congr 1
    funext k
    rw [Measure.smul_apply, (hemb (k + 1)).comap_apply, smul_eq_mul]
  have hgeo : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := by
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have : IsFiniteMeasure ν := ⟨by
    rw [hνapp _ MeasurableSet.univ]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k ↦ ?_) hgeo.lt_top
    calc (2⁻¹ : ℝ≥0∞) ^ (k + 1) * γ (f^[k + 1] '' univ) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 1 :=
          mul_le_mul_right prob_le_one _
      _ = _ := mul_one _⟩
  have : NullSingletonClass ν := ⟨fun x ↦ by
    rw [hνapp _ (measurableSet_singleton x)]
    refine ENNReal.tsum_eq_zero.2 fun k ↦ ?_
    rw [Set.image_singleton, hγv (measure_singleton _), mul_zero]⟩
  set e := Straighten.straightenHomeo ν
  refine ⟨e, fun N hN ↦ ?_⟩
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set M := e ⁻¹' N'
  have hMm : MeasurableSet M := e.continuous.measurable (measurableSet_toMeasurable _ _)
  have hM := Straighten.volume_image ν hMm
  rw [e.image_preimage, hN'] at hM
  have hνM : ν M = 0 := (add_eq_zero.1 hM.symm).1
  have hγM : ∀ k, γ (f^[k + 1] '' M) = 0 := by
    intro k
    rw [hνapp _ hMm] at hνM
    have := ENNReal.tsum_eq_zero.1 hνM k
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by simp))
  have hfM : MeasurableSet (f '' M) := (hemb 1).measurableSet_image' hMm
  have hνfM : ν (f '' M) = 0 := by
    rw [hνapp _ hfM]
    refine ENNReal.tsum_eq_zero.2 fun k ↦ ?_
    rw [Set.image_image, show (fun x ↦ f^[k + 1] (f x)) = f^[k + 1 + 1] from
      funext fun x ↦ (Function.iterate_succ_apply f (k + 1) x).symm, hγM (k + 1), mul_zero]
  have hvfM : volume (f '' M) = 0 := hvγ (by simpa using hγM 0)
  have h0 : volume (e '' (f '' M)) = 0 := by
    rw [Straighten.volume_image ν hfM, hνfM, hvfM, add_zero]
  refine measure_mono_null ?_ h0
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨f (e.symm x), ⟨e.symm x, ?_, rfl⟩, rfl⟩
  show e (e.symm x) ∈ N'
  rw [e.apply_symm_apply]
  exact subset_toMeasurable _ _ hx

end Funktor.ScottishBook139Line
