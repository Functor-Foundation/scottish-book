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

public import FormalConjecturesForMathlib.Probability.CantorSpace
public import FormalConjecturesForMathlib.Probability.CDF.IntegralTransform
public import Mathlib.Topology.Instances.CantorSet

/-!
# The Cantor distribution and the Cantor staircase

The fair coin measure on Cantor space `ℕ → Bool` has no atoms. Pushed to the line through the
homeomorphism of `ℕ → Bool` with the Cantor ternary set, it gives the Cantor distribution, an
atomless probability measure carried by `cantorSet`. Its distribution function is the Cantor
function ("devil's staircase"): continuous, monotone, `0` on `(-∞, 0]`, `1` on `[1, ∞)` and constant
on every interval that misses the Cantor set.

Mathlib's `cantorFunction` is a different object (the map `f ↦ ∑ c ^ n [f n]` from sequences of
bits to the line), hence the name `cantorStaircase` here.

## Main definitions

* `CantorSpace.cantorSetCode`: the coding `ℕ → Bool → ℝ` of the Cantor set.
* `ProbabilityTheory.cantorDistribution`: the image of `CantorSpace.coinMeasure` under it.
* `ProbabilityTheory.cantorStaircase`: its cumulative distribution function.

## Main statements

* `CantorSpace.coinMeasure_singleton`, `ProbabilityTheory.cantorDistribution_singleton`: no atoms.
* `ProbabilityTheory.cantorDistribution_compl_cantorSet`: the measure is carried by `cantorSet`.
* `ProbabilityTheory.continuous_cantorStaircase`, `ProbabilityTheory.monotone_cantorStaircase`,
  `ProbabilityTheory.cantorStaircase_of_nonpos`, `ProbabilityTheory.cantorStaircase_of_one_le`.
* `ProbabilityTheory.cantorStaircase_eq_of_forall_notMem`: constancy off the Cantor set.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CantorSpace

/-- The fair coin measure on Cantor space has no atoms. -/
theorem coinMeasure_singleton (x : ℕ → Bool) : coinMeasure {x} = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 2⁻¹) (by norm_num)) fun n ↦ ?_) bot_le
  rw [← coinMeasure_wordCylinder (fun i : Fin n ↦ x i)]
  exact measure_mono fun y hy ↦ by
    rw [mem_singleton_iff] at hy; subst hy; exact fun i ↦ rfl

instance : NullSingletonClass coinMeasure := ⟨coinMeasure_singleton⟩

/-- The coding of the Cantor ternary set by sequences of bits, as a map to the line. -/
noncomputable def cantorSetCode (x : ℕ → Bool) : ℝ := (cantorSetHomeomorphNatToBool.symm x : ℝ)

theorem continuous_cantorSetCode : Continuous cantorSetCode :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

theorem cantorSetCode_injective : Function.Injective cantorSetCode :=
  Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective

theorem cantorSetCode_mem (x : ℕ → Bool) : cantorSetCode x ∈ cantorSet :=
  (cantorSetHomeomorphNatToBool.symm x).2

end CantorSpace

namespace ProbabilityTheory

open CantorSpace

/-- The Cantor distribution: the fair coin measure carried to the Cantor ternary set. -/
noncomputable def cantorDistribution : Measure ℝ := coinMeasure.map cantorSetCode

instance : IsProbabilityMeasure cantorDistribution :=
  Measure.isProbabilityMeasure_map continuous_cantorSetCode.measurable.aemeasurable

theorem cantorDistribution_compl_cantorSet : cantorDistribution cantorSetᶜ = 0 := by
  rw [cantorDistribution, Measure.map_apply continuous_cantorSetCode.measurable
    isClosed_cantorSet.measurableSet.compl]
  convert measure_empty (μ := coinMeasure)
  ext x; simpa using cantorSetCode_mem x

theorem cantorDistribution_singleton (t : ℝ) : cantorDistribution {t} = 0 := by
  rw [cantorDistribution, Measure.map_apply continuous_cantorSetCode.measurable
    (measurableSet_singleton t)]
  by_cases h : ∃ x, cantorSetCode x = t
  · obtain ⟨x, rfl⟩ := h
    rw [show cantorSetCode ⁻¹' {cantorSetCode x} = {x} from
      ext fun y ↦ by simp [cantorSetCode_injective.eq_iff]]
    exact coinMeasure_singleton x
  · push Not at h
    rw [show cantorSetCode ⁻¹' {t} = ∅ from ext fun y ↦ by simp [h y]]
    exact measure_empty

instance : NullSingletonClass cantorDistribution := ⟨cantorDistribution_singleton⟩

/-- A set missing the Cantor set is null for the Cantor distribution. -/
theorem cantorDistribution_eq_zero_of_disjoint {s : Set ℝ} (hs : Disjoint s cantorSet) :
    cantorDistribution s = 0 :=
  measure_mono_null (fun _ hx hc ↦ hs.notMem_of_mem_left hx hc) cantorDistribution_compl_cantorSet

/-- The Cantor function ("devil's staircase"), the distribution function of
`cantorDistribution`. -/
noncomputable def cantorStaircase (u : ℝ) : ℝ := cdf cantorDistribution u

theorem cantorStaircase_eq (u : ℝ) : cantorStaircase u = cantorDistribution.real (Iic u) :=
  cdf_eq_real cantorDistribution u

theorem continuous_cantorStaircase : Continuous cantorStaircase := continuous_cdf cantorDistribution

theorem monotone_cantorStaircase : Monotone cantorStaircase := (cdf cantorDistribution).mono

theorem cantorStaircase_nonneg (u : ℝ) : 0 ≤ cantorStaircase u := cdf_nonneg cantorDistribution u

theorem cantorStaircase_le_one (u : ℝ) : cantorStaircase u ≤ 1 := cdf_le_one cantorDistribution u

theorem cantorStaircase_of_nonpos {u : ℝ} (hu : u ≤ 0) : cantorStaircase u = 0 := by
  have h : cantorDistribution (Iic u) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
      cantorDistribution_compl_cantorSet (cantorDistribution_singleton 0))
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl fun hc ↦ h (le_antisymm (hx.trans hu) (cantorSet_subset_unitInterval hc).1)
  rw [cantorStaircase_eq, measureReal_def, h, ENNReal.toReal_zero]

theorem cantorStaircase_of_one_le {u : ℝ} (hu : 1 ≤ u) : cantorStaircase u = 1 := by
  have h : cantorDistribution (Iic u)ᶜ = 0 := measure_mono_null
    (fun x hx hc ↦ hx ((cantorSet_subset_unitInterval hc).2.trans hu))
    cantorDistribution_compl_cantorSet
  rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    tsub_eq_zero_iff_le] at h
  rw [cantorStaircase_eq, measureReal_def, le_antisymm prob_le_one h, ENNReal.toReal_one]

theorem cantorStaircase_zero : cantorStaircase 0 = 0 := cantorStaircase_of_nonpos le_rfl

theorem cantorStaircase_one : cantorStaircase 1 = 1 := cantorStaircase_of_one_le le_rfl

/-- The Cantor function is constant on every interval `(s, t]` missing the Cantor set. -/
theorem cantorStaircase_eq_of_forall_notMem {s t : ℝ} (hst : s ≤ t)
    (h : ∀ u ∈ Ioc s t, u ∉ cantorSet) : cantorStaircase t = cantorStaircase s := by
  refine le_antisymm ?_ (monotone_cantorStaircase hst)
  rw [cantorStaircase_eq, cantorStaircase_eq, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc cantorDistribution (Iic t)
      ≤ cantorDistribution (Iic s ∪ Ioc s t) := measure_mono fun u hu ↦ by
        by_cases hus : u ≤ s
        · exact Or.inl hus
        · exact Or.inr ⟨not_le.mp hus, hu⟩
    _ ≤ cantorDistribution (Iic s) + cantorDistribution (Ioc s t) := measure_union_le _ _
    _ = cantorDistribution (Iic s) := by
        rw [cantorDistribution_eq_zero_of_disjoint
          (disjoint_left.mpr fun u hu ↦ h u hu), add_zero]

end ProbabilityTheory
