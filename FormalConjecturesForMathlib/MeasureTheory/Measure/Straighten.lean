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

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Straightening a nonatomic finite measure on the line

`Straighten.straightenHomeo ν`: for a finite measure `ν` on `ℝ` without atoms, the map
`h(x) = x + ν((0, x])` for `x ≥ 0` and `h(x) = x - ν((x, 0])` for `x < 0` (that is,
`x + ν((-∞, x])` up to an additive constant) is a homeomorphism of `ℝ` that carries `ν + λ` to
Lebesgue measure `λ` (`Straighten.map_symm_volume`, `Straighten.volume_image`:
`λ(h(S)) = ν(S) + λ(S)` for measurable `S`). This is a special case of the one-dimensional
Oxtoby–Ulam theorem on homeomorphic measures: sets that are null for `ν + λ` become Lebesgue null.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Straighten

variable (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]

/-- `x ↦ x + ν((0, x])` for `x ≥ 0` and `x ↦ x - ν((x, 0])` for `x < 0`. -/
noncomputable def straighten (x : ℝ) : ℝ := x + ∫ _ in (0 : ℝ)..x, (1 : ℝ) ∂ν

omit [IsFiniteMeasure ν] [NullSingletonClass ν] in
lemma integral_one {a b : ℝ} (hab : a ≤ b) : ∫ _ in a..b, (1 : ℝ) ∂ν = ν.real (Ioc a b) := by
  rw [intervalIntegral.integral_const', Ioc_eq_empty (not_lt.2 hab), measureReal_empty, sub_zero,
    smul_eq_mul, mul_one]

omit [NullSingletonClass ν] in
lemma straighten_sub {a b : ℝ} (hab : a ≤ b) :
    straighten ν b - straighten ν a = (b - a) + ν.real (Ioc a b) := by
  have h := intervalIntegral.integral_interval_sub_left (μ := ν) (f := fun _ ↦ (1 : ℝ)) (a := 0)
    (b := b) (c := a) intervalIntegrable_const intervalIntegrable_const
  unfold straighten
  rw [integral_one ν hab] at h
  linarith

lemma continuous_straighten : Continuous (straighten ν) :=
  continuous_id.add (intervalIntegral.continuous_primitive (fun _ _ ↦ intervalIntegrable_const) 0)

omit [NullSingletonClass ν] in
lemma strictMono_straighten : StrictMono (straighten ν) := fun a b hab ↦ by
  have := straighten_sub ν hab.le
  have : 0 ≤ ν.real (Ioc a b) := measureReal_nonneg
  linarith

omit [NullSingletonClass ν] in
lemma abs_integral_le (x : ℝ) : |∫ _ in (0 : ℝ)..x, (1 : ℝ) ∂ν| ≤ ν.real univ := by
  rcases le_total 0 x with h | h
  · rw [integral_one ν h, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  · rw [intervalIntegral.integral_symm, integral_one ν h, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)

lemma surjective_straighten : Function.Surjective (straighten ν) := by
  refine (continuous_straighten ν).surjective ?_ ?_
  · refine tendsto_atTop_mono (fun x ↦ ?_)
      (tendsto_atTop_add_const_right _ (-ν.real univ) tendsto_id)
    have := abs_le.1 (abs_integral_le ν x)
    simp only [id, straighten]
    linarith [this.1]
  · refine tendsto_atBot_mono (fun x ↦ ?_)
      (tendsto_atBot_add_const_right _ (ν.real univ) tendsto_id)
    have := abs_le.1 (abs_integral_le ν x)
    simp only [id, straighten]
    linarith [this.2]

/-- The straightening homeomorphism. -/
noncomputable def straightenHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (straighten ν) (strictMono_straighten ν)
    (surjective_straighten ν)).toHomeomorph

lemma straightenHomeo_apply (x : ℝ) : straightenHomeo ν x = straighten ν x := rfl

/-- **A special case of one-dimensional Oxtoby–Ulam.** The straightening homeomorphism carries
`ν + λ` to `λ`: `λ(h(S)) = ν(S) + λ(S)`. -/
theorem map_symm_volume : Measure.map (straightenHomeo ν).symm volume = ν + volume := by
  refine (Measure.ext_of_Ioc' (ν + volume) _ (fun a b _ ↦ ?_) fun a b hab ↦ ?_).symm
  · rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_Ioc_lt_top.ne⟩
  rw [Measure.map_apply (straightenHomeo ν).symm.continuous.measurable measurableSet_Ioc,
    Homeomorph.preimage_symm]
  show (ν + volume : Measure ℝ) (Ioc a b) = volume ((StrictMono.orderIsoOfSurjective (straighten ν)
    (strictMono_straighten ν) (surjective_straighten ν)) '' Ioc a b)
  rw [OrderIso.image_Ioc, Real.volume_Ioc, Measure.add_apply, Real.volume_Ioc]
  simp only [StrictMono.coe_orderIsoOfSurjective]
  rw [straighten_sub ν hab.le, ENNReal.ofReal_add (by linarith) measureReal_nonneg,
    ofReal_measureReal (measure_ne_top _ _), add_comm]

lemma volume_image {S : Set ℝ} (hS : MeasurableSet S) :
    volume (straightenHomeo ν '' S) = ν S + volume S := by
  have h := congrArg (fun m : Measure ℝ ↦ m S) (map_symm_volume ν)
  simpa [Measure.map_apply (straightenHomeo ν).symm.continuous.measurable hS,
    Homeomorph.preimage_symm] using h

end Straighten

end
