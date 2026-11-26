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

public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Continuity of translation in measure on the real line

For a measurable function `g : ℝ → ℝ`, the translates `t ↦ g (t + τ)` converge to `g` in measure
on every bounded interval as `τ → 0`: for every `ε > 0` the measure of the set of `t ∈ [a, b]`
with `ε ≤ |g (t + τ) - g t|` tends to `0`
(`MeasureTheory.tendsto_volume_setOf_le_abs_sub_comp_add`).

The proof cuts `[-M, M]` into finitely many intervals of length `ε / 2`, discards the set where
`|g| > M` (small for large `M`), and applies the continuity of preimages under measure-preserving
maps (`MeasureTheory.tendsto_measure_symmDiff_preimage_nhds_zero`) to the preimages of these
intervals under `g`. The two general steps are separate statements: large values of an
a.e.-measurable function on a set of finite measure have small measure
(`MeasureTheory.tendsto_measure_setOf_lt_norm_atTop`), and the set where `g ∘ σ` and `g` differ by
at least `ε` is covered by the large values and by the symmetric differences `σ ⁻¹' A ∆ A` of the
cells (`MeasureTheory.setOf_le_abs_sub_comp_subset`, using
`MeasureTheory.exists_lt_mem_Ico_add_mul_of_mem_Icc`, with the measure bound
`MeasureTheory.measure_setOf_le_abs_sub_comp_le`). For a single cell `A` the symmetric
difference `((· + τ) ⁻¹' A) ∆ A` has small measure
(`MeasureTheory.tendsto_volume_preimage_add_right_symmDiff`), and so do finite sums of them
(`MeasureTheory.tendsto_sum_volume_preimage_add_right_symmDiff`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal symmDiff

namespace MeasureTheory

/-- The translations `t ↦ t + τ` of the real line, as a continuous family of continuous maps. -/
noncomputable def realAddRightFamily : C(ℝ, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun p : ℝ × ℝ ↦ p.2 + p.1, by fun_prop⟩

@[simp]
theorem realAddRightFamily_apply (τ t : ℝ) : realAddRightFamily τ t = t + τ := rfl

/-- Large values of an a.e.-measurable function on a set of finite measure have small measure:
`μ {x ∈ s | M < ‖f x‖} → 0` as `M → ∞`. -/
theorem tendsto_measure_setOf_lt_norm_atTop {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : α → E}
    (hf : AEMeasurable f μ) {s : Set α} (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) :
    Tendsto (fun M : ℝ ↦ μ {x ∈ s | M < ‖f x‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun M : ℝ ↦ {x ∈ s | M < ‖f x‖})
    (fun M ↦ hs.inter (nullMeasurableSet_lt aemeasurable_const hf.norm))
    (fun M M' hMM' x hx ↦ ⟨hx.1, hMM'.trans_lt hx.2⟩)
    ⟨0, ne_top_of_le_ne_top hμs (measure_mono fun x hx ↦ hx.1)⟩
  have h0 : (⋂ M : ℝ, {x ∈ s | M < ‖f x‖}) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl _ (mem_iInter.1 hx ‖f x‖).2
  rwa [h0, measure_empty] at h

/-- A point of `[a, b]` lies in one of the first `⌈(b - a) / δ⌉₊ + 1` cells
`[a + k δ, a + (k + 1) δ)` of the partition of `[a, ∞)` into intervals of length `δ`. -/
theorem exists_lt_mem_Ico_add_mul_of_mem_Icc {a b x δ : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc a b) :
    ∃ k < ⌈(b - a) / δ⌉₊ + 1, x ∈ Ico (a + k * δ) (a + (k + 1) * δ) := by
  have h0 : 0 ≤ (x - a) / δ := div_nonneg (by linarith [hx.1]) hδ.le
  refine ⟨⌊(x - a) / δ⌋₊, Nat.lt_succ_of_le ((Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)),
    ?_, ?_⟩
  · gcongr; exact hx.2
  · have := Nat.floor_le h0
    rw [le_div_iff₀ hδ] at this
    linarith
  · have := Nat.lt_floor_add_one ((x - a) / δ)
    rw [div_lt_iff₀ hδ] at this
    linarith

/-- If `σ` maps `S` into `C`, the points `t ∈ S` with `ε ≤ |g (σ t) - g t|` are covered by the
places where `|g| > M` on `C` (at `t` or at `σ t`) and by the symmetric differences
`σ ⁻¹' A k ∆ A k` of the preimages `A k ⊆ C` of the cells `[-M + k δ, -M + (k + 1) δ)`, `δ ≤ ε`. -/
theorem setOf_le_abs_sub_comp_subset {X : Type*} {g : X → ℝ} {σ : X → X} {S C : Set X}
    (hσ : ∀ t ∈ S, t ∈ C ∧ σ t ∈ C) {ε δ M : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    {t ∈ S | ε ≤ |g (σ t) - g t|} ⊆
      {t ∈ C | M < |g t|} ∪ σ ⁻¹' {t ∈ C | M < |g t|} ∪
        ⋃ k ∈ Finset.range (⌈(M - -M) / δ⌉₊ + 1),
          (σ ⁻¹' {t ∈ C | g t ∈ Ico (-M + k * δ) (-M + (k + 1) * δ)}) ∆
            {t ∈ C | g t ∈ Ico (-M + k * δ) (-M + (k + 1) * δ)} := by
  rintro t ⟨ht, hgt⟩
  obtain ⟨htC, hσC⟩ := hσ t ht
  by_cases h1 : M < |g t|
  · exact Or.inl (Or.inl ⟨htC, h1⟩)
  by_cases h2 : M < |g (σ t)|
  · exact Or.inl (Or.inr ⟨hσC, h2⟩)
  obtain ⟨k, hkK, hk⟩ := exists_lt_mem_Ico_add_mul_of_mem_Icc hδ (abs_le.1 (not_lt.1 h1))
  refine Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hkK)) (Or.inr ⟨⟨htC, hk⟩, ?_⟩))
  rintro ⟨-, hl, hr⟩
  have : |g (σ t) - g t| < ε := abs_lt.2 ⟨by linarith [hk.1, hk.2], by linarith [hk.1, hk.2]⟩
  linarith

/-- Measure form of `setOf_le_abs_sub_comp_subset`: if `σ` maps `S` into `C`, the measure of the
set of `t ∈ S` with `ε ≤ |g (σ t) - g t|` is at most the measure of the places where `|g| > M` on
`C` (at `t` and at `σ t`) plus the measures of the symmetric differences `σ ⁻¹' A k ∆ A k`. -/
theorem measure_setOf_le_abs_sub_comp_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g : X → ℝ} {σ : X → X} {S C : Set X} (hσ : ∀ t ∈ S, t ∈ C ∧ σ t ∈ C) {ε δ M : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) :
    μ {t ∈ S | ε ≤ |g (σ t) - g t|} ≤
      μ {t ∈ C | M < |g t|} + μ (σ ⁻¹' {t ∈ C | M < |g t|}) +
        ∑ k ∈ Finset.range (⌈(M - -M) / δ⌉₊ + 1),
          μ ((σ ⁻¹' {t ∈ C | g t ∈ Ico (-M + k * δ) (-M + (k + 1) * δ)}) ∆
            {t ∈ C | g t ∈ Ico (-M + k * δ) (-M + (k + 1) * δ)}) :=
  (measure_mono (setOf_le_abs_sub_comp_subset hσ hδ hδε)).trans <| (measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _))

/-- Translation is continuous in measure on sets of finite measure: for such `A ⊆ ℝ`,
`volume (((· + τ) ⁻¹' A) ∆ A) → 0` as `τ → 0`. -/
theorem tendsto_volume_preimage_add_right_symmDiff {A : Set ℝ} (hA : NullMeasurableSet A)
    (hAfin : volume A ≠ ∞) :
    Tendsto (fun τ : ℝ ↦ volume (((· + τ) ⁻¹' A) ∆ A)) (𝓝 0) (𝓝 0) := by
  have h0 : realAddRightFamily 0 ⁻¹' A = A := by ext; simp
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume)
    (realAddRightFamily.continuous.tendsto 0)
    (.of_forall fun τ ↦ measurePreserving_add_right volume τ)
    (measurePreserving_add_right volume 0) hA hAfin
  rw [h0] at h
  exact h

/-- Finite sums of the symmetric differences `((· + τ) ⁻¹' A i) ∆ A i` of sets of finite measure
tend to `0` as `τ → 0`. -/
theorem tendsto_sum_volume_preimage_add_right_symmDiff {ι : Type*} (s : Finset ι)
    {A : ι → Set ℝ} (hA : ∀ i ∈ s, NullMeasurableSet (A i)) (hAfin : ∀ i ∈ s, volume (A i) ≠ ∞) :
    Tendsto (fun τ : ℝ ↦ ∑ i ∈ s, volume (((· + τ) ⁻¹' A i) ∆ A i)) (𝓝 0) (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s fun i hi ↦
    tendsto_volume_preimage_add_right_symmDiff (hA i hi) (hAfin i hi)

/-- **Continuity of translation in measure.** For a measurable `g : ℝ → ℝ` and `ε > 0`, the measure
of the set of `t ∈ [a, b]` with `ε ≤ |g (t + τ) - g t|` tends to `0` as `τ → 0`. -/
theorem tendsto_volume_setOf_le_abs_sub_comp_add {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun τ ↦ volume {t ∈ Icc a b | ε ≤ |g (t + τ) - g t|}) (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη3 : (0 : ℝ≥0∞) < η / 3 := ENNReal.div_pos hη.ne' (by simp)
  set C := Icc (a - 1) (b + 1)
  have hCfin : volume C ≠ ∞ := by simp [C]
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_setOf_lt_norm_atTop
    hg.aemeasurable measurableSet_Icc.nullMeasurableSet hCfin) (η / 3) hη3).exists
  set A : ℕ → Set ℝ := fun k ↦ {t ∈ C | g t ∈ Ico (-M + k * (ε / 2)) (-M + (k + 1) * (ε / 2))}
  have hsym := tendsto_sum_volume_preimage_add_right_symmDiff
    (Finset.range (⌈(M - -M) / (ε / 2)⌉₊ + 1)) (A := A)
    (fun k _ ↦ (measurableSet_Icc.inter (hg measurableSet_Ico)).nullMeasurableSet)
    fun k _ ↦ ne_top_of_le_ne_top hCfin (measure_mono fun t ht ↦ ht.1)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsym (η / 3) hη3,
    Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with τ hτ hτ1
  refine (measure_setOf_le_abs_sub_comp_le volume (g := g) (σ := (· + τ)) (S := Icc a b)
    (C := C) (M := M) (fun t ht ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1, hτ1.1], by linarith [ht.2, hτ1.2]⟩⟩) (half_pos hε)
    (half_le_self hε.le)).trans ?_
  rw [measure_preimage_add_right, ← ENNReal.add_thirds η]
  gcongr <;> simpa only [Real.norm_eq_abs] using hM

end MeasureTheory
