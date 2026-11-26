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

public import FormalConjecturesForMathlib.Topology.FixedPoint.BrouwerConvex
public import Mathlib.Order.CompletePartialOrder
/-!
# The Schauder–Tychonoff fixed point theorem

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 7), on top of the PR 6 draft
`exists_fixedPoint_of_isCompact_of_convex'`.

Let `K` be a nonempty compact convex subset of a Hausdorff locally convex real topological vector
space, and `f` a continuous self-map of `K`. Then `f` has a fixed point.

Proof (classical): for every symmetric convex open neighbourhood `W` of `0`, a Schauder projection
built from gauges of `W` and Brouwer's theorem on a standard simplex give `y ∈ K` with
`f y - y ∈ W` (`exists_approx_fixedPoint`, from `exists_finset_sum_schauderWeight_pos`: finitely
many translates of `W` cover `K`; `exists_schauderCoeff_comp_eq`: the Brouwer step;
`sum_schauderCoeff_smul_sub_mem`: the Schauder combination of `z` lies in `z + W`). The sets
`{y ∈ K | f y - y ∈ closure W}` are closed, nonempty and directed, so they have a common point
(`exists_forall_sub_mem_closure_of_isCompact`), which is a fixed point because `E` is Hausdorff:
a nonzero vector lies outside the closure of some symmetric convex open neighbourhood of `0`
(`exists_symm_convex_isOpen_notMem_closure`).
-/

@[expose] public section

namespace Brouwer

open Set Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

omit [IsTopologicalAddGroup E] in
lemma gauge_lt_one_iff_mem {W : Set E} (hWc : Convex ℝ W) (hW0 : (0 : E) ∈ W) (hWo : IsOpen W)
    (z : E) : gauge W z < 1 ↔ z ∈ W :=
  Set.ext_iff.1 (setOfPred_gauge_lt_one_eq_self_of_isOpen hWc hW0 hWo) z

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- If `W ∋ 0` is convex and `x i - z ∈ W` for every index of positive weight, then the convex
combination `∑ l i • x i` lies in `z + W`. -/
lemma sum_smul_sub_mem_of_convex {ι : Type*} [Fintype ι] {W : Set E} (hWc : Convex ℝ W)
    (hW0 : (0 : E) ∈ W) {l : ι → ℝ} (hl : l ∈ stdSimplex ℝ ι) {x : ι → E} {z : E}
    (hx : ∀ i, 0 < l i → x i - z ∈ W) : (∑ i, l i • x i) - z ∈ W := by
  classical
  let u : ι → E := fun i ↦ if 0 < l i then x i - z else 0
  have hu : ∀ i, u i ∈ W := by
    intro i
    simp only [u]
    split_ifs with hpos
    · exact hx i hpos
    · exact hW0
  have hsum : ∑ i, l i • u i = (∑ i, l i • x i) - z := by
    have h1 : ∀ i, l i • u i = l i • (x i - z) := by
      intro i
      simp only [u]
      split_ifs with hpos
      · rfl
      · have : l i = 0 := le_antisymm (not_lt.1 hpos) (hl.1 i)
        simp [this]
    simp_rw [h1, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl.2, one_smul]
  exact hsum ▸ hWc.sum_mem (fun i _ ↦ hl.1 i) hl.2 (fun i _ ↦ hu i)

section Schauder

variable {ι : Type*}

/-- The Schauder weight `max 0 (1 - gauge W (z - x i))` of `z` at the point `x i`: positive
exactly when `z ∈ x i + W` (for `W` open, convex, containing `0`). -/
noncomputable def schauderWeight (W : Set E) (x : ι → E) (i : ι) (z : E) : ℝ :=
  max 0 (1 - gauge W (z - x i))

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma schauderWeight_nonneg (W : Set E) (x : ι → E) (i : ι) (z : E) :
    0 ≤ schauderWeight W x i z :=
  le_max_left _ _

omit [IsTopologicalAddGroup E] in
lemma schauderWeight_pos_iff {W : Set E} (hWc : Convex ℝ W) (hW0 : (0 : E) ∈ W)
    (hWo : IsOpen W) (x : ι → E) (i : ι) (z : E) : 0 < schauderWeight W x i z ↔ z - x i ∈ W := by
  rw [schauderWeight, lt_max_iff, ← gauge_lt_one_iff_mem hWc hW0 hWo]
  simp only [lt_irrefl, false_or, sub_pos]

lemma continuous_schauderWeight {W : Set E} (hWc : Convex ℝ W) (hWn : W ∈ 𝓝 (0 : E))
    (x : ι → E) (i : ι) : Continuous (schauderWeight W x i) :=
  continuous_const.max (continuous_const.sub
    ((continuous_gauge hWc hWn).comp (continuous_id.sub continuous_const)))

variable [Fintype ι]

/-- The normalised Schauder weights of `z`, a point of the standard simplex when `z` lies in
some `x i + W`. -/
noncomputable def schauderCoeff (W : Set E) (x : ι → E) (z : E) : ι → ℝ :=
  fun i ↦ schauderWeight W x i z / ∑ j, schauderWeight W x j z

omit [IsTopologicalAddGroup E] in
lemma sum_schauderWeight_pos {W : Set E} (hWc : Convex ℝ W) (hW0 : (0 : E) ∈ W)
    (hWo : IsOpen W) {x : ι → E} {z : E} {i : ι} (hi : z - x i ∈ W) :
    0 < ∑ j, schauderWeight W x j z :=
  ((schauderWeight_pos_iff hWc hW0 hWo x i z).2 hi).trans_le
    (Finset.single_le_sum (fun j _ ↦ schauderWeight_nonneg W x j z) (Finset.mem_univ i))

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma schauderCoeff_mem_stdSimplex {W : Set E} {x : ι → E} {z : E}
    (hS : 0 < ∑ j, schauderWeight W x j z) : schauderCoeff W x z ∈ stdSimplex ℝ ι := by
  refine ⟨fun i ↦ div_nonneg (schauderWeight_nonneg W x i z) hS.le, ?_⟩
  simp only [schauderCoeff]
  rw [← Finset.sum_div]
  exact div_self hS.ne'

omit [IsTopologicalAddGroup E] in
lemma sub_mem_of_schauderCoeff_pos {W : Set E} (hWc : Convex ℝ W) (hW0 : (0 : E) ∈ W)
    (hWo : IsOpen W) {x : ι → E} {z : E} {i : ι} (h : 0 < schauderCoeff W x z i) :
    z - x i ∈ W := by
  refine (schauderWeight_pos_iff hWc hW0 hWo x i z).1 ?_
  by_contra hc
  rw [schauderCoeff, le_antisymm (not_lt.1 hc) (schauderWeight_nonneg W x i z), zero_div] at h
  exact lt_irrefl _ h

lemma continuousOn_schauderCoeff {W : Set E} (hWc : Convex ℝ W) (hWn : W ∈ 𝓝 (0 : E))
    (x : ι → E) {s : Set E} (hs : ∀ z ∈ s, 0 < ∑ j, schauderWeight W x j z) :
    ContinuousOn (schauderCoeff W x) s := by
  refine continuousOn_pi.2 fun i ↦ ?_
  exact (continuous_schauderWeight hWc hWn x i).continuousOn.div
    (continuous_finsetSum _ fun j _ ↦ continuous_schauderWeight hWc hWn x j).continuousOn
    fun z hz ↦ (hs z hz).ne'

end Schauder

/-- If `W ∋ 0` is open and convex, finitely many translates `x + W` with `x ∈ K` cover a compact
set `K`, so the Schauder weights of these points have positive sum at every `z ∈ K`. -/
lemma exists_finset_sum_schauderWeight_pos {W : Set E} (hW0 : (0 : E) ∈ W) (hWo : IsOpen W)
    (hWc : Convex ℝ W) {K : Set E} (hK : IsCompact K) :
    ∃ t : Finset E, ↑t ⊆ K ∧ ∀ z ∈ K, 0 < ∑ j : t, schauderWeight W (↑) j z := by
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ (fun z ↦ z - x) ⁻¹' W)
    (fun x _ ↦ (hWo.preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using hW0))
  refine ⟨t, htK, fun z hz ↦ ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
  exact sum_schauderWeight_pos hWc hW0 hWo (i := ⟨y, hy⟩) hzy

/-- **Brouwer step of the Schauder projection.** If the Schauder weights of finitely many points
`x i ∈ K` have positive sum on a nonempty compact convex set `K` and `f` is a continuous self-map
of `K`, then `l ↦ schauderCoeff W x (f (∑ i, l i • x i))` has a fixed point in the standard
simplex. -/
lemma exists_schauderCoeff_comp_eq {ι : Type*} [Fintype ι] {W : Set E} (hWc : Convex ℝ W)
    (hWn : W ∈ 𝓝 (0 : E)) {x : ι → E} {K : Set E} (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hxK : ∀ i, x i ∈ K) {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K)
    (hS : ∀ z ∈ K, 0 < ∑ j, schauderWeight W x j z) :
    ∃ l ∈ stdSimplex ℝ ι, schauderCoeff W x (f (∑ i, l i • x i)) = l := by
  classical
  obtain ⟨i₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hS _ hne.some_mem).ne'
  let σ : (ι → ℝ) → E := fun l ↦ ∑ i, l i • x i
  have hσc : Continuous σ :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hσK : MapsTo σ (stdSimplex ℝ ι) K := fun l hl ↦
    hconv.sum_mem (fun i _ ↦ hl.1 i) hl.2 (fun i _ ↦ hxK i)
  obtain ⟨l, hl, hfix⟩ := exists_fixedPoint_of_isCompact_of_convex'
    ⟨_, single_mem_stdSimplex ℝ i₀⟩ (isCompact_stdSimplex ℝ ι) (convex_stdSimplex ℝ ι)
    ((continuousOn_schauderCoeff hWc hWn x hS).comp (hf.comp hσc.continuousOn hσK)
      (hmaps.comp hσK))
    (fun l hl ↦ schauderCoeff_mem_stdSimplex (hS _ (hmaps (hσK hl))))
  exact ⟨l, hl, hfix.eq⟩

omit [IsTopologicalAddGroup E] in
/-- For a symmetric open convex `W ∋ 0`, the Schauder combination `∑ i, schauderCoeff W x z i • x i`
of `z` lies in `z + W`. -/
lemma sum_schauderCoeff_smul_sub_mem {ι : Type*} [Fintype ι] {W : Set E} (hW0 : (0 : E) ∈ W)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hWs : ∀ z ∈ W, -z ∈ W) {x : ι → E} {z : E}
    (hS : 0 < ∑ j, schauderWeight W x j z) : (∑ i, schauderCoeff W x z i • x i) - z ∈ W :=
  sum_smul_sub_mem_of_convex hWc hW0 (schauderCoeff_mem_stdSimplex hS) fun i hpos ↦ by
    simpa using hWs _ (sub_mem_of_schauderCoeff_pos hWc hW0 hWo hpos)

/-- Approximate fixed points: `f y - y ∈ W` for some `y ∈ K`. -/
theorem exists_approx_fixedPoint {W : Set E} (hW0 : (0 : E) ∈ W) (hWo : IsOpen W)
    (hWc : Convex ℝ W) (hWs : ∀ z ∈ W, -z ∈ W) {K : Set E} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ y ∈ K, f y - y ∈ W := by
  -- finitely many translates `x + W`, `x ∈ t ⊆ K`, cover `K`; Brouwer on the standard simplex
  obtain ⟨t, htK, hS⟩ := exists_finset_sum_schauderWeight_pos hW0 hWo hWc hK
  obtain ⟨l, hl, hfix⟩ := exists_schauderCoeff_comp_eq hWc (hWo.mem_nhds hW0) hne hconv
    (fun i ↦ htK i.2) hf hmaps hS
  have hσK : ∑ i, l i • (i : E) ∈ K := hconv.sum_mem (fun i _ ↦ hl.1 i) hl.2 fun i _ ↦ htK i.2
  -- `σ l - f (σ l)` is a convex combination of points `x i - f (σ l) ∈ W`
  have hyz := sum_schauderCoeff_smul_sub_mem hW0 hWo hWc hWs (hS _ (hmaps hσK))
  rw [hfix] at hyz
  exact ⟨_, hσK, by simpa using hWs _ hyz⟩

/-- **Approximate fixed points have a limit.** If `f` is a continuous self-map of a nonempty
compact convex set `K` in a Hausdorff space, there is a single `y ∈ K` with `f y - y ∈ closure W`
for every symmetric convex open neighbourhood `W` of `0`: the sets of such `y` are compact,
nonempty by `exists_approx_fixedPoint`, and directed under inclusion. -/
theorem exists_forall_sub_mem_closure_of_isCompact [T2Space E] {K : Set E} (hne : K.Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) {f : E → E} (hf : ContinuousOn f K)
    (hmaps : MapsTo f K K) : ∃ y ∈ K, ∀ W : Set E, (0 : E) ∈ W → IsOpen W → Convex ℝ W →
      (∀ z ∈ W, -z ∈ W) → f y - y ∈ closure W := by
  let ι := {W : Set E // (0 : E) ∈ W ∧ IsOpen W ∧ Convex ℝ W ∧ ∀ z ∈ W, -z ∈ W}
  have : Nonempty ι := ⟨⟨univ, trivial, isOpen_univ, convex_univ, fun _ _ ↦ trivial⟩⟩
  let A : ι → Set E := fun W ↦ K ∩ (fun y ↦ f y - y) ⁻¹' closure W.1
  have hAcl : ∀ W, IsClosed (A W) := fun W ↦
    (hf.sub continuousOn_id).preimage_isClosed_of_isClosed hK.isClosed isClosed_closure
  have hAn : ∀ W, (A W).Nonempty := by
    intro W
    obtain ⟨y, hy, hyW⟩ := exists_approx_fixedPoint W.2.1 W.2.2.1 W.2.2.2.1 W.2.2.2.2 hne hK
      hconv hf hmaps
    exact ⟨y, hy, subset_closure hyW⟩
  have hAd : Directed (· ⊇ ·) A := by
    intro W₁ W₂
    refine ⟨⟨W₁.1 ∩ W₂.1, ⟨W₁.2.1, W₂.2.1⟩, W₁.2.2.1.inter W₂.2.2.1,
      W₁.2.2.2.1.inter W₂.2.2.2.1, fun z hz ↦ ⟨W₁.2.2.2.2 z hz.1, W₂.2.2.2.2 z hz.2⟩⟩, ?_, ?_⟩
    · exact fun y hy ↦ ⟨hy.1, closure_mono inter_subset_left hy.2⟩
    · exact fun y hy ↦ ⟨hy.1, closure_mono inter_subset_right hy.2⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hAd hAn
    (fun W ↦ hK.of_isClosed_subset (hAcl W) inter_subset_left) hAcl
  rw [mem_iInter] at hy
  exact ⟨y, (hy (Classical.arbitrary ι)).1, fun W h0 ho hc hs ↦ (hy ⟨W, h0, ho, hc, hs⟩).2⟩

/-- In a `T₁` locally convex space, a nonzero vector `z` lies outside the closure of some
symmetric convex open neighbourhood of `0`. -/
theorem exists_symm_convex_isOpen_notMem_closure [T1Space E] [LocallyConvexSpace ℝ E] {z : E}
    (hz : z ≠ 0) :
    ∃ W : Set E, (0 : E) ∈ W ∧ IsOpen W ∧ Convex ℝ W ∧ (∀ x ∈ W, -x ∈ W) ∧ z ∉ closure W := by
  -- a closed neighbourhood of `0` missing `z`, then a convex open one inside it
  obtain ⟨C, ⟨hC0, hCcl⟩, hCsub⟩ := (closed_nhds_basis (0 : E)).mem_iff.1
    (isOpen_compl_singleton.mem_nhds (Ne.symm hz) : ({z}ᶜ : Set E) ∈ 𝓝 0)
  obtain ⟨V, ⟨hV0, hVo, hVc⟩, hVC⟩ := (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 hC0
  refine ⟨V ∩ -V, ⟨hV0, by simpa using hV0⟩, hVo.inter hVo.neg, hVc.inter hVc.neg,
    fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩, fun h ↦ hCsub ?_ rfl⟩
  exact (closure_mono (inter_subset_left.trans hVC)).trans hCcl.closure_subset h

/-- **T1. Schauder–Tychonoff fixed point theorem.** A continuous self-map of a nonempty compact
convex subset of a Hausdorff locally convex real topological vector space has a fixed point. -/
theorem tychonoff_fixed_point [T2Space E] [LocallyConvexSpace ℝ E] {K : Set E}
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K) {f : E → E}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, Function.IsFixedPt f x := by
  obtain ⟨y, hyK, hy⟩ := exists_forall_sub_mem_closure_of_isCompact hne hK hconv hf hmaps
  refine ⟨y, hyK, by_contra fun hne0 ↦ ?_⟩
  obtain ⟨W, hW0, hWo, hWc, hWs, hW⟩ := exists_symm_convex_isOpen_notMem_closure
    (sub_ne_zero.2 hne0)
  exact hW (hy W hW0 hWo hWc hWs)

end Brouwer
