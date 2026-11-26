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

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Functions absolutely continuous on lines

A function `f` on a box `∏ᵢ [aᵢ, bᵢ] ⊆ ℝⁿ` is *absolutely continuous on lines* (ACL, Tonelli 1926,
Nikodym 1933) if its restriction to almost every line segment parallel to a coordinate axis is
absolutely continuous. Together with integrability of the partial derivatives this characterises the
Sobolev space `W^{1,p}` (not formalised here).

## Main declarations

* `MeasureTheory.AbsolutelyContinuousOnLines f a b`: the ACL condition on the box `[a, b]`.
* `ContDiff.absolutelyContinuousOnLines`: `C¹` functions are absolutely continuous on lines.
* `MeasureTheory.not_absolutelyContinuousOnLines_step`: a jump is not, so the condition is not
  trivial.
-/

@[expose] public section

namespace MeasureTheory

open Set Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [SeminormedAddCommGroup F]

/-- `f` is *absolutely continuous on lines* in the box `[a, b] = ∏ᵢ [aᵢ, bᵢ]`: for every coordinate
`i` and almost every `x` in the box, the restriction `t ↦ f (update x i t)` of `f` to the line through
`x` parallel to the `i`-th axis is absolutely continuous on every compact subinterval of `(aᵢ, bᵢ)`.

This is the ACL condition of Tonelli and Nikodym. The exceptional set is measured in the box itself
rather than in the `(n - 1)`-dimensional set of lines; for a nondegenerate box (`a i < b i` for all
`i`) both versions are equivalent by Fubini's theorem, since the union of a set of lines parallel to an
axis is null exactly when the set of lines is null (not formalised here). Both endpoints `c` and `d`
range over the open segment, so the condition depends only on the values of `f` in the open box. -/
def AbsolutelyContinuousOnLines (f : (ι → ℝ) → F) (a b : ι → ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ c ∈ Ioo (a i) (b i), ∀ d ∈ Ioo (a i) (b i),
    AbsolutelyContinuousOnInterval (fun t ↦ f (Function.update x i t)) c d

/-- A `C¹` function is absolutely continuous on lines in every box. -/
theorem _root_.ContDiff.absolutelyContinuousOnLines {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (ι → ℝ) → F} (hf : ContDiff ℝ 1 f) (a b : ι → ℝ) :
    AbsolutelyContinuousOnLines f a b := by
  intro i
  refine ae_of_all _ fun x c d _ _ ↦ ?_
  exact (hf.comp (contDiff_update 1 x i)).contDiffOn.absolutelyContinuousOnInterval

theorem absolutelyContinuousOnLines_const (y : F) (a b : ι → ℝ) :
    AbsolutelyContinuousOnLines (fun _ ↦ y) a b := by
  intro i
  refine ae_of_all _ fun x c d _ _ ↦ ?_
  exact (LipschitzWith.const (α := ℝ) y).lipschitzOnWith.absolutelyContinuousOnInterval

/-- A jump is not absolutely continuous on lines: the indicator of `{x | 1 / 2 < x 0}` on the unit
interval `[0, 1] ⊆ ℝ¹`. -/
theorem not_absolutelyContinuousOnLines_step :
    ¬ AbsolutelyContinuousOnLines (fun x : Fin 1 → ℝ ↦ if x 0 ≤ 1 / 2 then (0 : ℝ) else 1) 0 1 := by
  intro h
  have hμ : volume.restrict (Icc (0 : Fin 1 → ℝ) 1) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc_pi]
    simp
  have := ae_neBot.mpr hμ
  obtain ⟨x, hx⟩ := (h 0).exists
  have hac := hx (1 / 4) (by norm_num) (3 / 4) (by norm_num)
  have hc := hac.continuousOn (1 / 2) (by rw [uIcc_of_le (by norm_num)]; norm_num)
  simp only [Function.update_self] at hc
  have hsub : Ioc (1 / 2 : ℝ) (3 / 4) ⊆ uIcc (1 / 4) (3 / 4) := by
    rw [uIcc_of_le (by norm_num)]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)
  have h1 : ContinuousWithinAt (fun t : ℝ ↦ if t ≤ 1 / 2 then (0 : ℝ) else 1) (Ioc (1 / 2) (3 / 4))
      (1 / 2) := hc.mono hsub
  have hne : (𝓝[Ioc (1 / 2 : ℝ) (3 / 4)] (1 / 2)).NeBot :=
    left_nhdsWithin_Ioc_neBot (by norm_num)
  have h2 : Tendsto (fun t : ℝ ↦ if t ≤ 1 / 2 then (0 : ℝ) else 1) (𝓝[Ioc (1 / 2) (3 / 4)] (1 / 2))
      (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : ¬ t ≤ 1 / 2 := not_le.mpr ht.1
    rw [if_neg this]
  have := tendsto_nhds_unique h1.tendsto h2
  norm_num at this

end MeasureTheory
