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

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Approximately continuous functions are measurable

A function `f` on a metric measure space is *approximately continuous* at `x` (with respect to
`μ`) if for every neighbourhood `U` of `f x` the set of points where `f` lies outside `U` has
density zero at `x`, densities being taken along closed balls. This is continuity for the density
topology (Denjoy 1915); the sets involved need not be measurable, and `μ` of them is the outer
measure.

The density condition is imposed on all points, so it controls also non-measurable sets: if the
complement of a set `E` has density zero at every point of `E`, then `E` is null measurable,
because almost every point of the complement is a density point of the complement (Lebesgue's
density theorem for arbitrary sets, `Besicovitch.ae_tendsto_measure_inter_div`). Consequently a
function approximately continuous at every point is null measurable, and almost everywhere
measurable when the Borel σ-algebra of the codomain is countably generated.

## Main definitions

* `MeasureTheory.ApproximatelyContinuousAt μ f x`: `f` is approximately continuous at `x`.

## Main results

* `MeasureTheory.nullMeasurableSet_of_tendsto_measure_compl_inter_div`: a set whose complement
  has density zero at each of its points is null measurable.
* `ContinuousAt.approximatelyContinuousAt`: continuity implies approximate continuity.
* `MeasureTheory.nullMeasurable_of_forall_approximatelyContinuousAt`,
  `MeasureTheory.aemeasurable_of_forall_approximatelyContinuousAt`: a function approximately
  continuous everywhere is null measurable, and a.e. measurable.

## References

* A. Denjoy, *Mémoire sur les nombres dérivés des fonctions continues*, J. Math. Pures Appl. (7) 1
  (1915), 105–240.
* A. M. Bruckner, *Differentiation of Real Functions*, 2nd ed., CRM Monograph Series 5, AMS 1994,
  Chapter II.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace MeasureTheory

variable {β γ : Type*} [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  [SecondCountableTopology β] [HasBesicovitchCovering β]
  {μ : Measure β} [IsLocallyFiniteMeasure μ]

/-- A set whose complement has density zero at each of its points is null measurable. -/
theorem nullMeasurableSet_of_tendsto_measure_compl_inter_div {E : Set β}
    (h : ∀ x ∈ E, Tendsto (fun r ↦ μ (Eᶜ ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
      (𝓝 0)) :
    NullMeasurableSet E μ := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div μ Eᶜ
  rw [ae_iff] at hae
  obtain ⟨T, hET, hTm, hT0⟩ := exists_measurable_superset_of_null hae
  have hsub : E ⊆ T := fun x hx ↦ hET fun h1 ↦ zero_ne_one (tendsto_nhds_unique (h x hx) h1)
  rw [Measure.restrict_apply hTm] at hT0
  have hE : E = T \ (T ∩ Eᶜ) := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, not_and, not_not]
    exact ⟨fun hx ↦ ⟨hsub hx, fun _ ↦ hx⟩, fun ⟨hT, h⟩ ↦ h hT⟩
  rw [hE]
  exact hTm.nullMeasurableSet.diff (NullMeasurableSet.of_null hT0)

variable [TopologicalSpace γ]

/-- `f` is approximately continuous at `x` with respect to `μ`: for every neighbourhood `U` of
`f x`, the set of points where `f` is outside `U` has density zero at `x`. -/
def ApproximatelyContinuousAt (μ : Measure β) (f : β → γ) (x : β) : Prop :=
  ∀ U ∈ 𝓝 (f x),
    Tendsto (fun r ↦ μ ({y | f y ∉ U} ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 0)

omit [BorelSpace β] [SecondCountableTopology β] [HasBesicovitchCovering β]
  [IsLocallyFiniteMeasure μ] in
/-- A function continuous at `x` is approximately continuous at `x`. -/
theorem _root_.ContinuousAt.approximatelyContinuousAt {μ : Measure β} {f : β → γ} {x : β}
    (hf : ContinuousAt f x) : ApproximatelyContinuousAt μ f x := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf hU)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have : {y | f y ∉ U} ∩ closedBall x r = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y ⟨hy, hyr⟩ ↦ hy (hball ?_)
    exact lt_of_le_of_lt (mem_closedBall.1 hyr) hr.2
  simp [this]

variable [MeasurableSpace γ] [BorelSpace γ]

/-- A function that is approximately continuous at every point is null measurable. -/
theorem nullMeasurable_of_forall_approximatelyContinuousAt {f : β → γ}
    (hf : ∀ x, ApproximatelyContinuousAt μ f x) : NullMeasurable f μ := by
  have hopen : ∀ s : Set γ, IsOpen s → NullMeasurableSet (f ⁻¹' s) μ := fun s hs ↦
    nullMeasurableSet_of_tendsto_measure_compl_inter_div fun x hx ↦ by
      simpa [preimage, compl_ofPred] using hf x s (hs.mem_nhds hx)
  exact measurable_of_isOpen (δ := NullMeasurableSpace β μ) hopen

/-- A function that is approximately continuous at every point is almost everywhere measurable
(when the Borel σ-algebra of the codomain is countably generated). -/
theorem aemeasurable_of_forall_approximatelyContinuousAt [SecondCountableTopology γ] {f : β → γ}
    (hf : ∀ x, ApproximatelyContinuousAt μ f x) : AEMeasurable f μ :=
  (nullMeasurable_of_forall_approximatelyContinuousAt hf).aemeasurable

end MeasureTheory
