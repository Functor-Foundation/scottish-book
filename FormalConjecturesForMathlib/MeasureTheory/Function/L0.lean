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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The space `L⁰` with the metric of convergence in measure

For a measure `μ` on `α`, `L⁰(μ; E)` is the space of `μ`-a.e. classes of almost everywhere strongly
measurable functions `α → E` (Mathlib's `α →ₘ[μ] E`). For a finite measure `μ` it is a metric space
with
`d(f, g) = ∫ ‖f - g‖ / (1 + ‖f - g‖) dμ`,
whose topology is the topology of convergence in measure (this identification is not formalised
here). For `E = ℝ` and Lebesgue measure on an interval this is the classical complete separable metric
space of measurable functions modulo equality almost everywhere.

We use a type synonym `MeasureTheory.L0 E μ` of `α →ₘ[μ] E`, so that the metric does not interfere
with any other structure on `α →ₘ[μ] E`.

## Main declarations

* `MeasureTheory.L0 E μ`: the type synonym, with `L0.ofAEEqFun`, `L0.toAEEqFun` and a coercion to
  functions.
* `MeasureTheory.L0.truncate t = t / (1 + t)`.
* `MeasureTheory.L0.instMetricSpace`: the metric of convergence in measure for finite `μ`.
* `MeasureTheory.L0.dist_le_measureReal_univ`, `MeasureTheory.L0.dist_const`: the metric is bounded by
  `μ univ`, and two constant classes are at distance `‖a - b‖ / (1 + ‖a - b‖) · μ univ`, so it is
  not trivial.
-/

@[expose] public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The space `L⁰(μ; E)` of `μ`-a.e. classes of almost everywhere strongly measurable functions
`α → E`, as a type synonym for `α →ₘ[μ] E`. For a finite measure it carries the metric of
convergence in measure `d(f, g) = ∫ ‖f - g‖ / (1 + ‖f - g‖) dμ`. -/
def L0 (E : Type*) [NormedAddCommGroup E] (μ : Measure α) : Type _ := α →ₘ[μ] E

namespace L0

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure α}

/-- The identification of `α →ₘ[μ] E` with `L0 E μ`. -/
def ofAEEqFun : (α →ₘ[μ] E) ≃ L0 E μ := Equiv.refl _

/-- The underlying a.e. class of an element of `L0 E μ`. -/
def toAEEqFun : L0 E μ ≃ (α →ₘ[μ] E) := Equiv.refl _

noncomputable instance : CoeFun (L0 E μ) (fun _ ↦ α → E) := ⟨fun f ↦ (toAEEqFun f : α → E)⟩

theorem aestronglyMeasurable (f : L0 E μ) : AEStronglyMeasurable f μ :=
  (toAEEqFun f).aestronglyMeasurable

theorem ext {f g : L0 E μ} (h : f =ᵐ[μ] g) : f = g :=
  toAEEqFun.injective (AEEqFun.ext h)

theorem coeFn_ofAEEqFun (f : α →ₘ[μ] E) : (ofAEEqFun f : α → E) = f := rfl

/-- The bounded increasing function `t ↦ t / (1 + t)` used in the metric of convergence in
measure. -/
noncomputable def truncate (t : ℝ) : ℝ := t / (1 + t)

theorem truncate_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ truncate t :=
  div_nonneg ht (by linarith)

theorem truncate_le_one {t : ℝ} (ht : 0 ≤ t) : truncate t ≤ 1 :=
  (div_le_one (by linarith)).2 (by linarith)

theorem truncate_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : truncate s ≤ truncate t := by
  unfold truncate
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem truncate_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    truncate (s + t) ≤ truncate s + truncate t := by
  unfold truncate
  have h1 : s / (1 + (s + t)) ≤ s / (1 + s) :=
    div_le_div_of_nonneg_left hs (by linarith) (by linarith)
  have h2 : t / (1 + (s + t)) ≤ t / (1 + t) :=
    div_le_div_of_nonneg_left ht (by linarith) (by linarith)
  rw [add_div]
  linarith

theorem truncate_eq_zero {t : ℝ} (ht : 0 ≤ t) : truncate t = 0 ↔ t = 0 := by
  unfold truncate
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact fun h ↦ Or.inl h

theorem aestronglyMeasurable_truncate (f g : L0 E μ) :
    AEStronglyMeasurable (fun a ↦ truncate ‖f a - g a‖) μ := by
  have h : AEMeasurable (fun a ↦ ‖f a - g a‖) μ :=
    (f.aestronglyMeasurable.sub g.aestronglyMeasurable).norm.aemeasurable
  exact (h.div (aemeasurable_const.add h)).aestronglyMeasurable

variable [IsFiniteMeasure μ]

theorem integrable_truncate (f g : L0 E μ) : Integrable (fun a ↦ truncate ‖f a - g a‖) μ :=
  Integrable.of_bound (aestronglyMeasurable_truncate f g) 1 (ae_of_all _ fun a ↦ by
    rw [Real.norm_of_nonneg (truncate_nonneg (norm_nonneg _))]
    exact truncate_le_one (norm_nonneg _))

/-- The metric of convergence in measure on `L⁰(μ; E)` for a finite measure `μ`:
`d(f, g) = ∫ ‖f - g‖ / (1 + ‖f - g‖) dμ`. -/
noncomputable instance : MetricSpace (L0 E μ) where
  dist f g := ∫ a, truncate ‖f a - g a‖ ∂μ
  dist_self f := by simp [truncate]
  dist_comm f g := by simp_rw [norm_sub_rev]
  dist_triangle f g h := by
    rw [← integral_add (integrable_truncate f g) (integrable_truncate g h)]
    refine integral_mono (integrable_truncate f h)
      ((integrable_truncate f g).add (integrable_truncate g h)) fun a ↦ ?_
    calc truncate ‖f a - h a‖ ≤ truncate (‖f a - g a‖ + ‖g a - h a‖) :=
          truncate_mono (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ _ := truncate_add_le (norm_nonneg _) (norm_nonneg _)
  eq_of_dist_eq_zero {f g} h := by
    refine ext ?_
    have h0 := (integral_eq_zero_iff_of_nonneg (fun a ↦ truncate_nonneg (norm_nonneg _))
      (integrable_truncate f g)).1 h
    filter_upwards [h0] with a ha
    rw [← sub_eq_zero, ← norm_eq_zero, ← truncate_eq_zero (norm_nonneg _)]
    exact ha

theorem dist_def (f g : L0 E μ) : dist f g = ∫ a, truncate ‖f a - g a‖ ∂μ := rfl

theorem dist_le_measureReal_univ (f g : L0 E μ) : dist f g ≤ μ.real Set.univ := by
  rw [dist_def]
  calc ∫ a, truncate ‖f a - g a‖ ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (integrable_truncate f g) (integrable_const 1)
          fun a ↦ truncate_le_one (norm_nonneg _)
    _ = μ.real Set.univ := by simp

/-- The distance between two constant classes. -/
theorem dist_const (a b : E) :
    dist (ofAEEqFun (AEEqFun.const α a) : L0 E μ) (ofAEEqFun (AEEqFun.const α b)) =
      truncate ‖a - b‖ * μ.real Set.univ := by
  rw [dist_def]
  have h : (fun x ↦ truncate ‖(ofAEEqFun (AEEqFun.const α a) : L0 E μ) x -
      (ofAEEqFun (AEEqFun.const α b) : L0 E μ) x‖) =ᵐ[μ] fun _ ↦ truncate ‖a - b‖ := by
    filter_upwards [AEEqFun.coeFn_const (μ := μ) α a, AEEqFun.coeFn_const (μ := μ) α b]
      with x ha hb
    simp only [coeFn_ofAEEqFun, ha, hb, Function.const_apply]
  rw [integral_congr_ae h]
  simp [mul_comm]

end L0

end MeasureTheory
