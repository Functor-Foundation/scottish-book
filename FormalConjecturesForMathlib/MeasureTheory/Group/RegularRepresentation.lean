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

public import FormalConjecturesForMathlib.Topology.Algebra.StrongIso
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The left regular representation is a topological embedding

For a locally compact group `G` with a left invariant regular measure `μ` that charges open sets,
left translation `f ↦ f (g⁻¹ ·)` on `L²(G, μ)` gives a homomorphism
`MeasureTheory.regRep μ : G →* StrongIso ℝ (Lp ℝ 2 μ)`. It is continuous (continuity of the `Gᵈᵐᵃ`
action on `Lp`) and it is a topological embedding: if `V` is an open set of finite measure around
`1` and `g ∉ V V⁻¹`, then the translate of the indicator of `V` is at distance `√(2 μ V)` from it.

## Main declarations

* `MeasureTheory.leftTransl μ g`: left translation by `g` as a linear isometry of `Lp ℝ 2 μ`.
* `MeasureTheory.regRep μ`: the left regular representation.
* `MeasureTheory.continuous_regRep`, `MeasureTheory.isInducing_regRep`,
  `MeasureTheory.isEmbedding_regRep`.

Auxiliary statements:

* `IsTopologicalGroup.isInducing_of_comap_nhds_one_le`: a continuous homomorphism of topological
  groups is inducing as soon as the pullback of `𝓝 1` is finer than `𝓝 1`.
* `MeasureTheory.exists_isOpen_one_mem_mul_inv_subset`: in a locally compact group every
  neighbourhood `W` of `1` contains `V V⁻¹` for an open `V ∋ 1` of finite measure.
* `MeasureTheory.dist_leftTransl_indicator`: the translate of the indicator of `V` by `g ∉ V V⁻¹`
  is at distance `√(2 μ V)` from it.
-/

open MeasureTheory Topology Filter DomMulAct Pointwise
open scoped ENNReal

@[expose] public noncomputable section

/- ### Inducing homomorphisms of topological groups -/

/-- A continuous homomorphism of topological groups is inducing as soon as the pullback of the
neighbourhood filter of `1` is finer than the neighbourhood filter of `1`. -/
lemma IsTopologicalGroup.isInducing_of_comap_nhds_one_le {G H F : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [FunLike F G H] [MonoidHomClass F G H] {f : F} (hf : Continuous f)
    (h : (𝓝 (1 : H)).comap f ≤ 𝓝 1) : IsInducing f := by
  refine IsTopologicalGroup.isInducing_iff_nhds_one.2 (le_antisymm ?_ h)
  have h1 := hf.tendsto 1
  rw [map_one] at h1
  exact h1.le_comap

namespace MeasureTheory

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

section Algebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
lemma norm_indicator_sub_sq {s t : Set G} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) :
    ‖indicatorConstLp 2 hs hμs (1 : ℝ) - indicatorConstLp 2 ht hμt (1 : ℝ)‖ ^ 2 =
      μ.real s + μ.real t - 2 * μ.real (s ∩ t) := by
  rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self, Set.inter_self]
  ring

variable [μ.IsMulLeftInvariant]

/-- Left translation `f ↦ f (g⁻¹ ·)` on `L²(G, μ)` as a linear isometric equivalence. -/
def leftTransl (g : G) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := mk g⁻¹ • f
  invFun f := mk g • f
  map_add' f h := smul_Lp_add _ f h
  map_smul' c f := smul_comm (mk g⁻¹) c f
  left_inv f := by
    change mk g • mk g⁻¹ • f = f
    rw [smul_smul, ← mk_mul, inv_mul_cancel, mk_one, one_smul]
  right_inv f := by
    change mk g⁻¹ • mk g • f = f
    rw [smul_smul, ← mk_mul, mul_inv_cancel, mk_one, one_smul]
  norm_map' f := norm_smul_Lp _ f

lemma leftTransl_apply (g : G) (f : Lp ℝ 2 μ) : leftTransl μ g f = mk g⁻¹ • f := rfl

/-- The left regular representation of `G` on `L²(G, μ)`. -/
def regRep : G →* StrongIso ℝ (Lp ℝ 2 μ) where
  toFun g := StrongIso.toIso.symm (leftTransl μ g)
  map_one' := by
    apply StrongIso.toIso.injective
    ext1 f
    change mk (1 : G)⁻¹ • f = f
    rw [inv_one, mk_one, one_smul]
  map_mul' g h := by
    apply StrongIso.toIso.injective
    ext1 f
    change mk (g * h)⁻¹ • f = mk g⁻¹ • mk h⁻¹ • f
    rw [smul_smul, ← mk_mul, mul_inv_rev]

lemma toIso_regRep_apply (g : G) (f : Lp ℝ 2 μ) :
    StrongIso.toIso (regRep μ g) f = leftTransl μ g f := rfl

/-- Translating the indicator of `V` by `g ∉ V V⁻¹` moves it by `√(2 μ V)`. -/
lemma norm_leftTransl_indicator_sub {V : Set G} (hV : MeasurableSet V) (hμV : μ V ≠ ∞) {g : G}
    (hg : g ∉ V * V⁻¹) :
    ‖leftTransl μ g (indicatorConstLp 2 hV hμV (1 : ℝ)) - indicatorConstLp 2 hV hμV (1 : ℝ)‖ ^ 2
      = 2 * μ.real V := by
  rw [leftTransl_apply, mk_smul_indicatorConstLp, norm_indicator_sub_sq]
  have hpre : μ.real ((fun x ↦ g⁻¹ • x) ⁻¹' V) = μ.real V := by
    simp only [measureReal_def, smul_eq_mul]
    rw [measure_preimage_mul]
  have hdis : (fun x ↦ g⁻¹ • x) ⁻¹' V ∩ V = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, smul_eq_mul, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2
    exact hg ⟨x, h2, (g⁻¹ * x)⁻¹, by simpa using h1, by group⟩
  rw [hpre, hdis, measureReal_empty]
  ring

/-- The translate of the indicator of `V` by `g ∉ V V⁻¹` is at distance `√(2 μ V)` from it. -/
lemma dist_leftTransl_indicator {V : Set G} (hV : MeasurableSet V) (hμV : μ V ≠ ∞) {g : G}
    (hg : g ∉ V * V⁻¹) :
    dist (leftTransl μ g (indicatorConstLp 2 hV hμV (1 : ℝ))) (indicatorConstLp 2 hV hμV (1 : ℝ))
      = Real.sqrt (2 * μ.real V) := by
  rw [dist_eq_norm, ← norm_leftTransl_indicator_sub μ hV hμV hg, Real.sqrt_sq (norm_nonneg _)]

end Algebra

section Neighbourhoods

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- In a locally compact group, every neighbourhood `W` of `1` contains `V V⁻¹` for an open
neighbourhood `V` of `1` of finite measure. -/
lemma exists_isOpen_one_mem_mul_inv_subset {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V * V⁻¹ ⊆ W ∧ μ V ≠ ∞ := by
  obtain ⟨U, hUo, hU1, hUW⟩ := exists_open_nhds_one_mul_subset hW
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨U ∩ U⁻¹ ∩ interior K, (hUo.inter hUo.inv).inter isOpen_interior,
    ⟨⟨hU1, by simpa using hU1⟩, mem_interior_iff_mem_nhds.2 hKn⟩, ?_, ?_⟩
  · refine (Set.mul_subset_mul (fun x hx ↦ hx.1.1) fun x hx ↦ ?_).trans hUW
    exact (Set.mem_inv.1 hx).1.2 |> fun h ↦ by simpa using h
  · exact ((measure_mono (Set.inter_subset_right.trans interior_subset)).trans_lt
      hK.measure_lt_top).ne

end Neighbourhoods

section Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.Regular]

lemma continuous_regRep : Continuous (regRep μ) := by
  refine StrongIso.isInducing_toFun.continuous_iff.2 (continuous_pi fun f ↦ ?_)
  have h1 : Continuous fun g : G ↦ (mk g⁻¹ : Gᵈᵐᵃ) := continuous_mk.comp continuous_inv
  exact h1.smul (continuous_const (y := f))

variable [μ.IsOpenPosMeasure]

lemma isInducing_regRep : IsInducing (regRep μ) := by
  refine IsTopologicalGroup.isInducing_of_comap_nhds_one_le (continuous_regRep μ) fun W hW ↦ ?_
  obtain ⟨V, hVo, hV1, hVW, hμV⟩ := exists_isOpen_one_mem_mul_inv_subset μ hW
  have hpos : 0 < μ.real V := ENNReal.toReal_pos (hVo.measure_ne_zero μ ⟨1, hV1⟩) hμV
  set f := indicatorConstLp 2 hVo.measurableSet hμV (1 : ℝ)
  set r := Real.sqrt (2 * μ.real V)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  let N : Set (StrongIso ℝ (Lp ℝ 2 μ)) := {T | dist (StrongIso.toIso T f) f < r}
  have hN : N ∈ 𝓝 1 := by
    refine ((StrongIso.continuous_apply f).isOpen_preimage _ Metric.isOpen_ball).mem_nhds ?_
    change dist (StrongIso.toIso 1 f) f < r
    simpa using hr
  refine Filter.mem_comap.2 ⟨N, hN, fun g hg ↦ by_contra fun hgW ↦ ?_⟩
  exact (show dist (leftTransl μ g f) f < r from hg).ne
    (dist_leftTransl_indicator μ _ hμV fun h ↦ hgW (hVW h))

lemma isEmbedding_regRep [T2Space G] : IsEmbedding (regRep μ) :=
  (isInducing_regRep μ).isEmbedding

end Topology

end MeasureTheory
