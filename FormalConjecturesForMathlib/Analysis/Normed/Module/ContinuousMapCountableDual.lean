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

public import FormalConjecturesForMathlib.Analysis.Normed.Module.SeparableDual
public import FormalConjecturesForMathlib.Topology.ContinuousMap.JordanDecomposition
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The dual of `C(K, ℝ)` for a countable compact space `K`

For a countable compact Hausdorff space `K`, a positive functional on `C(K, ℝ)` is a sum of point
evaluations with summable nonnegative weights (Riesz–Markov–Kakutani and
`MeasureTheory.integral_countable`: `ContinuousMap.exists_summable_weights_of_nonneg`). With the
Jordan decomposition every bounded functional is an absolutely summable combination of point
evaluations (`ContinuousMap.exists_summable_abs_of_strongDual`), so the dual of `C(K, ℝ)` is
separable (`ContinuousMap.separableSpace_strongDual_of_countable`).
-/

@[expose] public section

open Set MeasureTheory CompactlySupported TopologicalSpace

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Weights

variable [T2Space K] [Countable K]

/-- On a countable compact Hausdorff space, a positive linear functional is a weighted sum of point
evaluations with summable nonnegative weights. -/
theorem exists_summable_weights_of_nonneg (ψ : C(K, ℝ) →ₗ[ℝ] ℝ)
    (hψ : ∀ f, 0 ≤ f → 0 ≤ ψ f) :
    ∃ w : K → ℝ, (∀ k, 0 ≤ w k) ∧ Summable w ∧ ∀ f, ψ f = ∑' k, w k * f k := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let L : C_c(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ψ (CompactlySupportedContinuousMap.continuousMapEquiv.symm f)
      map_add' := fun f g => by rw [← map_add]; rfl
      map_smul' := fun c f => by rw [← map_smul]; rfl }
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ L fun f hf => hψ _ hf
  set μ := RealRMK.rieszMeasure Λ
  refine ⟨fun k => μ.real {k}, fun k => measureReal_nonneg, ?_, fun f => ?_⟩
  · have hU : μ (⋃ k : K, {k}) = ∑' k : K, μ {k} :=
      measure_iUnion (fun i j hij => disjoint_singleton.2 hij) fun _ => measurableSet_singleton _
    rw [iUnion_of_singleton] at hU
    exact ENNReal.summable_toReal (hU ▸ measure_ne_top μ univ)
  · have h := RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
    rw [integral_countable] at h
    · have hΛ : Λ (CompactlySupportedContinuousMap.continuousMapEquiv f) = ψ f := rfl
      rw [hΛ] at h
      exact h.symm
    · exact (map_continuous f).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end Weights

/-- A summable family of weights against a continuous function on a compact space is summable. -/
theorem summable_mul_apply {w : K → ℝ} (hw : Summable w) (f : C(K, ℝ)) :
    Summable fun k => w k * f k :=
  (hw.abs.mul_right ‖f‖).of_norm_bounded fun k => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm k) (abs_nonneg _)

/-- On a countable compact Hausdorff space every bounded functional on `C(K, ℝ)` is an absolutely
summable combination of point evaluations. -/
theorem exists_summable_abs_of_strongDual [T2Space K] [Countable K] (φ : StrongDual ℝ C(K, ℝ)) :
    ∃ c : K → ℝ, Summable (fun k => |c k|) ∧ ∀ f, φ f = ∑' k, c k * f k := by
  obtain ⟨w₁, hw₁0, hw₁s, hw₁⟩ :=
    exists_summable_weights_of_nonneg (jordanPos φ) fun f hf => jordanPos_nonneg hf
  obtain ⟨w₂, hw₂0, hw₂s, hw₂⟩ := exists_summable_weights_of_nonneg
    (jordanPos φ - (φ : C(K, ℝ) →ₗ[ℝ] ℝ)) fun f hf => by
      simpa [sub_nonneg] using apply_le_jordanPos (φ := φ) hf
  refine ⟨fun k => w₁ k - w₂ k, (hw₁s.add hw₂s).of_nonneg_of_le (fun k => abs_nonneg _)
    fun k => ?_, fun f => ?_⟩
  · rw [abs_le]; constructor <;> linarith [hw₁0 k, hw₂0 k]
  · have h1 := hw₁ f
    have h2 := hw₂ f
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe] at h2
    simp_rw [sub_mul]
    rw [(summable_mul_apply hw₁s f).tsum_sub (summable_mul_apply hw₂s f),
      ← h1, ← h2]
    ring

/-- The dual of `C(K, ℝ)` is separable for a countable compact Hausdorff space `K`. -/
theorem separableSpace_strongDual_of_countable [T2Space K] [Countable K] :
    SeparableSpace (StrongDual ℝ C(K, ℝ)) :=
  NormedSpace.separableSpace_strongDual_of_forall_tsum (fun k => evalCLM ℝ k)
    (fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul]; exact f.norm_coe_le_norm k)
    fun φ => by
      obtain ⟨c, hc, h⟩ := exists_summable_abs_of_strongDual φ
      exact ⟨c, by simpa only [Real.norm_eq_abs] using hc, h⟩

end ContinuousMap
