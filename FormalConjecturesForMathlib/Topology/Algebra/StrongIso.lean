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

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The isometry group with the strong operator topology

`StrongIso 𝕜 E` is the group of linear isometric automorphisms of a seminormed space `E` with the
topology of pointwise convergence (the strong operator topology). It is a topological group (joint
continuity of evaluation; for the inverse, `‖U⁻¹x − V⁻¹x‖ = ‖V (U⁻¹x) − U (U⁻¹x)‖`), and it is second
countable when `E` is separable (the topology is induced by evaluation along a dense sequence).

## Main declarations

* `StrongIso 𝕜 E`: the type synonym for `E ≃ₗᵢ[𝕜] E` with the strong operator topology.
* `StrongIso.instIsTopologicalGroup`: it is a topological group.
* `StrongIso.isInducing_eval_denseSeq`, and the instance `SecondCountableTopology (StrongIso 𝕜 E)`
  for separable `E`.
-/

open Topology Filter Metric

@[expose] public noncomputable section

/-- The group of linear isometric automorphisms of `E`, with the topology of pointwise
convergence (the strong operator topology). -/
def StrongIso (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  E ≃ₗᵢ[𝕜] E

namespace StrongIso

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

instance : Group (StrongIso 𝕜 E) := inferInstanceAs (Group (E ≃ₗᵢ[𝕜] E))

/-- The underlying isometry. -/
def toIso : StrongIso 𝕜 E ≃* (E ≃ₗᵢ[𝕜] E) := MulEquiv.refl _

/-- The underlying function. -/
def toFun (U : StrongIso 𝕜 E) : E → E := fun x ↦ (toIso U) x

instance : TopologicalSpace (StrongIso 𝕜 E) := TopologicalSpace.induced toFun inferInstance

lemma isInducing_toFun : IsInducing (toFun : StrongIso 𝕜 E → E → E) := ⟨rfl⟩

lemma continuous_apply (x : E) : Continuous fun U : StrongIso 𝕜 E ↦ toIso U x :=
  (_root_.continuous_apply x).comp isInducing_toFun.continuous

@[simp] lemma toIso_mul (U V : StrongIso 𝕜 E) : toIso (U * V) = toIso U * toIso V := rfl

@[simp] lemma toIso_inv (U : StrongIso 𝕜 E) : toIso U⁻¹ = (toIso U)⁻¹ := rfl

/-- Evaluation is jointly continuous (the family is equicontinuous). -/
lemma continuous_eval : Continuous fun p : StrongIso 𝕜 E × E ↦ toIso p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨U₀, y₀⟩ ↦ ?_
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h1 : ∀ᶠ p : StrongIso 𝕜 E × E in 𝓝 (U₀, y₀), dist (toIso p.1 y₀) (toIso U₀ y₀) < ε / 2 :=
    ((continuous_apply y₀).comp continuous_fst).continuousAt.eventually
      (Metric.ball_mem_nhds _ (half_pos hε))
  have h2 : ∀ᶠ p : StrongIso 𝕜 E × E in 𝓝 (U₀, y₀), dist p.2 y₀ < ε / 2 :=
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [h1, h2] with p hp1 hp2
  calc dist (toIso p.1 p.2) (toIso U₀ y₀)
      ≤ dist (toIso p.1 p.2) (toIso p.1 y₀) + dist (toIso p.1 y₀) (toIso U₀ y₀) :=
        dist_triangle _ _ _
    _ = dist p.2 y₀ + dist (toIso p.1 y₀) (toIso U₀ y₀) := by
        rw [LinearIsometryEquiv.dist_map]
    _ < ε / 2 + ε / 2 := add_lt_add hp2 hp1
    _ = ε := add_halves ε

instance : IsTopologicalGroup (StrongIso 𝕜 E) where
  continuous_mul := by
    refine isInducing_toFun.continuous_iff.2 (continuous_pi fun x ↦ ?_)
    have : Continuous fun p : StrongIso 𝕜 E × StrongIso 𝕜 E ↦ toIso p.1 (toIso p.2 x) :=
      continuous_eval.comp (continuous_fst.prodMk ((continuous_apply x).comp continuous_snd))
    exact this
  continuous_inv := by
    refine isInducing_toFun.continuous_iff.2 (continuous_pi fun x ↦ ?_)
    refine continuous_iff_continuousAt.2 fun U₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set y := (toIso U₀)⁻¹ x
    filter_upwards [(continuous_apply y).continuousAt.eventually (Metric.ball_mem_nhds _ hε)]
      with U hU
    change dist ((toIso U)⁻¹ x) ((toIso U₀)⁻¹ x) < ε
    rw [← LinearIsometryEquiv.dist_map (toIso U)]
    have hx : toIso U₀ y = x := by
      change (toIso U₀) ((toIso U₀).symm x) = x
      exact LinearIsometryEquiv.apply_symm_apply _ x
    have hx' : toIso U ((toIso U)⁻¹ x) = x := by
      change (toIso U) ((toIso U).symm x) = x
      exact LinearIsometryEquiv.apply_symm_apply _ x
    rw [hx', ← hx, dist_comm]
    simpa [dist_comm] using hU

/-- With a separable `E`, the strong topology is induced by evaluation along a dense sequence. -/
lemma isInducing_eval_denseSeq [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    IsInducing fun (U : StrongIso 𝕜 E) (n : ℕ) ↦ toIso U (TopologicalSpace.denseSeq E n) := by
  set d := TopologicalSpace.denseSeq E
  set g : StrongIso 𝕜 E → ℕ → E := fun U n ↦ toIso U (d n)
  have hg : Continuous g := continuous_pi fun n ↦ continuous_apply (d n)
  refine isInducing_iff_nhds.2 fun U₀ ↦ le_antisymm (hg.tendsto U₀).le_comap ?_
  refine Filter.tendsto_id'.1 ?_
  refine isInducing_toFun.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun x ↦ ?_)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x (by positivity : 0 < ε / 3)
  have h : ∀ᶠ U in Filter.comap g (𝓝 (g U₀)), dist (g U n) (g U₀ n) < ε / 3 :=
    Filter.tendsto_comap.eventually
      ((((_root_.continuous_apply n : Continuous fun f : ℕ → E ↦ f n)).tendsto (g U₀)).eventually
        (Metric.ball_mem_nhds (g U₀ n) (by positivity : (0 : ℝ) < ε / 3)))
  filter_upwards [h] with U hU
  change dist (toIso U x) (toIso U₀ x) < ε
  calc dist (toIso U x) (toIso U₀ x)
      ≤ dist (toIso U x) (toIso U (d n)) + dist (toIso U (d n)) (toIso U₀ (d n))
          + dist (toIso U₀ (d n)) (toIso U₀ x) := dist_triangle4 _ _ _ _
    _ = dist x (d n) + dist (g U n) (g U₀ n) + dist x (d n) := by
        rw [LinearIsometryEquiv.dist_map, LinearIsometryEquiv.dist_map, dist_comm (d n) x]
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

instance [TopologicalSpace.SeparableSpace E] : SecondCountableTopology (StrongIso 𝕜 E) :=
  haveI : Nonempty E := ⟨0⟩
  isInducing_eval_denseSeq.secondCountableTopology

end StrongIso
