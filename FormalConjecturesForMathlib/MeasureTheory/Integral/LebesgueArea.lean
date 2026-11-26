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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Lebesgue area of a graph

For a real function `f` on a real inner product space `E` and a set `s ⊆ E`, the area of the graph
of `f` over `s` is `∫ₛ √(1 + ‖∇f‖²)` when `f` is regular enough (for instance Lipschitz, so that
`∇f` exists almost everywhere by Rademacher's theorem). For a merely continuous `f` Lebesgue's
definition is a relaxation: the area is the infimum of `liminf ∫ₛ √(1 + ‖∇φₙ‖²)` over sequences of
regular functions `φₙ` converging to `f` uniformly on `s`.

Lebesgue (1902) defined the area of a surface through approximating polyhedra. Here the
approximants are graphs of Lipschitz functions; we do not formalise that, over a closed square, the
two definitions give the same value. The Lipschitz infimum is at most the infimum over graphs of
piecewise affine functions, because these are Lipschitz. A sketch of the converse (not formalised,
and we have not checked it against a reference): a Lipschitz function `φ` on the square is the
uniform limit of its piecewise affine interpolants `Iₕφ` on regular triangulations of mesh
`h → 0`, with `∇(Iₕφ) → ∇φ` in `L¹` by interpolation estimates in `W^{1,p}`, `p > 2`; since
`v ↦ √(1 + ‖v‖²)` is `1`-Lipschitz, the areas converge, and a diagonal choice turns each Lipschitz
approximating sequence into a piecewise affine one with the same limit inferior of areas.

## Main declarations

* `MeasureTheory.graphArea s f μ`: `∫ₛ √(1 + ‖∇f‖²) dμ`.
* `MeasureTheory.lebesgueGraphArea s f μ`: the Lebesgue area of the graph of `f` over `s`.
* `MeasureTheory.measure_le_lebesgueGraphArea`: the area is at least the measure of `s`.
* `MeasureTheory.lebesgueGraphArea_le_graphArea`: for Lipschitz `f` the Lebesgue area is at most the
  integral of the area element.
* `MeasureTheory.lebesgueGraphArea_const`: a horizontal graph over `s` has area `μ s`.
-/

@[expose] public noncomputable section

open Filter Topology ENNReal

namespace MeasureTheory

theorem tendstoUniformlyOn_const_seq {α β : Type*} [UniformSpace β] (f : α → β) (s : Set α) :
    TendstoUniformlyOn (fun (_ : ℕ) ↦ f) f atTop s :=
  fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- The area element integral `∫ₛ √(1 + ‖∇f‖²) dμ` of the graph of `f` over `s`. It is the area of
the graph when `f` is Lipschitz (then `∇f` exists almost everywhere); for other functions it has no
geometric meaning and `lebesgueGraphArea` should be used. -/
def graphArea (s : Set E) (f : E → ℝ) (μ : Measure E := by volume_tac) : ℝ≥0∞ :=
  ∫⁻ x in s, ENNReal.ofReal √(1 + ‖gradient f x‖ ^ 2) ∂μ

/-- The Lebesgue area of the graph of `f` over `s`: the infimum, over all sequences of Lipschitz
functions `φₙ` converging to `f` uniformly on `s`, of `liminf (graphArea s φₙ μ)`. For `E = ℝ²`
with Lebesgue measure and `s` a closed square it is meant to agree with the classical Lebesgue area
of the nonparametric surface `z = f(x, y)`; this is not formalised (see the module docstring). -/
def lebesgueGraphArea (s : Set E) (f : E → ℝ) (μ : Measure E := by volume_tac) : ℝ≥0∞ :=
  ⨅ (φ : ℕ → E → ℝ) (_ : ∀ n, ∃ K, LipschitzWith K (φ n)) (_ : TendstoUniformlyOn φ f atTop s),
    liminf (fun n ↦ graphArea s (φ n) μ) atTop

variable {s : Set E} {f : E → ℝ} {μ : Measure E}

theorem one_le_ofReal_sqrt_one_add_sq (t : ℝ) : 1 ≤ ENNReal.ofReal √(1 + t ^ 2) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t]))

/-- The area element is at least `1`, so the graph is at least as large as its shadow. -/
theorem measure_le_graphArea (s : Set E) (f : E → ℝ) (μ : Measure E) : μ s ≤ graphArea s f μ := by
  rw [graphArea, ← setLIntegral_one]
  exact lintegral_mono fun x ↦ one_le_ofReal_sqrt_one_add_sq _

/-- The Lebesgue area of a graph over `s` is at least the measure of `s`. -/
theorem measure_le_lebesgueGraphArea (s : Set E) (f : E → ℝ) (μ : Measure E) :
    μ s ≤ lebesgueGraphArea s f μ := by
  refine le_iInf fun φ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
  exact le_liminf_of_le (by isBoundedDefault)
    (Eventually.of_forall fun n ↦ measure_le_graphArea s (φ n) μ)

/-- For a Lipschitz function the Lebesgue area is at most the integral of the area element. -/
theorem lebesgueGraphArea_le_graphArea {K : NNReal} (hf : LipschitzWith K f) :
    lebesgueGraphArea s f μ ≤ graphArea s f μ := by
  unfold lebesgueGraphArea
  refine (iInf_le _ (fun _ ↦ f)).trans <| (iInf_le _ (fun _ ↦ ⟨K, hf⟩)).trans <|
    (iInf_le _ (tendstoUniformlyOn_const_seq f s)).trans ?_
  rw [liminf_const]

theorem graphArea_const (s : Set E) (c : ℝ) (μ : Measure E) :
    graphArea s (fun _ ↦ c) μ = μ s := by
  simp [graphArea, gradient_fun_const]

/-- A horizontal graph `z = c` over `s` has Lebesgue area `μ s`. -/
theorem lebesgueGraphArea_const (s : Set E) (c : ℝ) (μ : Measure E) :
    lebesgueGraphArea s (fun _ ↦ c) μ = μ s :=
  le_antisymm ((lebesgueGraphArea_le_graphArea (LipschitzWith.const c)).trans_eq
    (graphArea_const s c μ)) (measure_le_lebesgueGraphArea s _ μ)

end MeasureTheory
