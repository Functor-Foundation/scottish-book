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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Construct

/-!
# Comparison of the measures

With `T s` the target cell and `C s` the domain cell of the word `s`, the limit homeomorphism `H`
maps `C s` onto `T s`; cells of one level cover the cube, overlap in null sets and become small.
Since `ρ₁ (C s)` and `ρ₂ (T s)` agree up to the factor `2`, so do `ρ₁.map H` and `ρ₂` on open sets;
hence, by outer regularity, each is absolutely continuous with respect to the other.

The step from cells to open sets holds for any system of closed cells which split into two
children, cover a set carrying the measure and become uniformly small
(`le_mul_of_isOpen_of_cells`, in any pseudometric space and with any constant). Its proof uses
that the union of the cells of level `k` inside an open set `U` increases with `k`
(`monotone_biUnion_cells_subset`), exhausts `U ∩ K` (`inter_subset_iUnion_biUnion_cells_subset`)
and has `μ`-measure at most `c * ν U` (`measure_biUnion_cells_subset_le`).
-/

@[expose] public section

open MeasureTheory Measure Set Function Filter Topology

namespace OxtobyUlam

variable {n : ℕ} [NeZero n] {ρ₁ ρ₂ : Measure (Fin n → ℝ)}

omit [NeZero n] in
/-- A measure that is at most twice another on open sets is absolutely continuous with respect to
it. -/
theorem absolutelyContinuous_of_le_two_mul_open {μ ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (h : ∀ U : Set (Fin n → ℝ), IsOpen U → μ U ≤ 2 * ν U) : μ ≪ ν := by
  intro N hN
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  have hr : ν N < (ε : ENNReal) / 2 := by
    rw [hN]; exact ENNReal.div_pos_iff.2 ⟨by exact_mod_cast hε.ne', by simp⟩
  obtain ⟨U, hNU, hU, hνU⟩ := N.exists_isOpen_lt_of_lt _ hr
  calc μ N ≤ μ U := measure_mono hNU
    _ ≤ 2 * ν U := h U hU
    _ ≤ 2 * ((ε : ENNReal) / 2) := by gcongr
    _ = 0 + ε := by rw [zero_add, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

omit [NeZero n] in
theorem le_ofReal_mul_of_real {μ ν : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B : Set (Fin n → ℝ)} {c : ℝ} (hc : 0 ≤ c) (h : μ.real A ≤ c * ν.real B) :
    μ A ≤ ENNReal.ofReal c * ν B := by
  rw [← ofReal_measureReal (μ := μ) (s := A), ← ofReal_measureReal (μ := ν) (s := B),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/- ### Unions of cells inside an open set -/

/-- If every cell `T s` is the union of its two children `T (false :: s)` and `T (true :: s)`,
then the union of the cells of level `k` contained in a set `U` increases with `k`. -/
theorem monotone_biUnion_cells_subset {X : Type*} {T : List Bool → Set X}
    (hchild : ∀ s, T s = T (false :: s) ∪ T (true :: s)) (U : Set X) :
    Monotone fun k ↦ ⋃ s ∈ {s : List Bool | s.length = k ∧ T s ⊆ U}, T s := by
  refine monotone_nat_of_le_succ fun k ↦ iUnion₂_subset fun s ⟨hsk, hsU⟩ ↦ ?_
  rw [hchild s] at hsU ⊢
  exact union_subset
    (subset_biUnion_of_mem (u := T) ⟨by simp [hsk], subset_union_left.trans hsU⟩)
    (subset_biUnion_of_mem (u := T) ⟨by simp [hsk], subset_union_right.trans hsU⟩)

/-- If the cells of each level cover `K` and the cells of a deep level are uniformly small, then
every point of `K` in an open set `U` lies in a cell contained in `U`. -/
theorem inter_subset_iUnion_biUnion_cells_subset {X : Type*} [PseudoMetricSpace X]
    {T : List Bool → Set X} {K U : Set X}
    (hcover : ∀ y ∈ K, ∀ k, ∃ s : List Bool, s.length = k ∧ y ∈ T s)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ s : List Bool, s.length = k →
      ∀ y ∈ T s, ∀ z ∈ T s, dist y z < ε) (hU : IsOpen U) :
    U ∩ K ⊆ ⋃ k, ⋃ s ∈ {s : List Bool | s.length = k ∧ T s ⊆ U}, T s := by
  rintro y ⟨hyU, hyK⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y hyU
  obtain ⟨k, hk⟩ := hsmall r hr
  obtain ⟨s, hs, hys⟩ := hcover y hyK k
  exact mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨s, ⟨hs, fun z hz ↦ hball
    (Metric.mem_ball.2 (hk s hs z hz y hys))⟩, hys⟩⟩

/-- Let the cells `T s` be closed, with cells of one level overlapping in `μ`- and `ν`-null sets.
If `μ (T s) ≤ c * ν (T s)` for every word `s`, then the union of the cells of level `k`
contained in `U` has `μ`-measure at most `c * ν U`. -/
theorem measure_biUnion_cells_subset_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : List Bool → Set X} (hT : ∀ s, IsClosed (T s))
    {μ ν : Measure X} (hnμ : ∀ s t : List Bool, s.length = t.length → s ≠ t → μ (T s ∩ T t) = 0)
    (hnν : ∀ s t : List Bool, s.length = t.length → s ≠ t → ν (T s ∩ T t) = 0)
    {c : ENNReal} (hle : ∀ s, μ (T s) ≤ c * ν (T s)) (U : Set X) (k : ℕ) :
    μ (⋃ s ∈ {s : List Bool | s.length = k ∧ T s ⊆ U}, T s) ≤ c * ν U := by
  classical
  set S := (words k).toFinset.filter fun s ↦ T s ⊆ U
  have hS : {s : List Bool | s.length = k ∧ T s ⊆ U} = ↑S := by ext s; simp [S, mem_words]
  have hsum : ∀ μ : Measure X,
      (∀ s t : List Bool, s.length = t.length → s ≠ t → μ (T s ∩ T t) = 0) →
      μ (⋃ s ∈ S, T s) = ∑ s ∈ S, μ (T s) := fun μ hnull ↦
    measure_biUnion_finset₀ (fun s hs t ht hst ↦ hnull s t (by simp_all [S, mem_words]) hst)
      fun s _ ↦ (hT s).measurableSet.nullMeasurableSet
  rw [hS, Finset.set_biUnion_coe, hsum μ hnμ]
  calc ∑ s ∈ S, μ (T s) ≤ ∑ s ∈ S, c * ν (T s) := Finset.sum_le_sum fun s _ ↦ hle s
    _ = c * ν (⋃ s ∈ S, T s) := by rw [← Finset.mul_sum, hsum ν hnν]
    _ ≤ c * ν U := by gcongr; exact iUnion₂_subset fun s hs ↦ (Finset.mem_filter.1 hs).2

/- ### From cells to open sets -/

/-- **Comparison on open sets from comparison on cells.** Let `T s`, for words `s`, be closed sets
such that each is the union of its two children, the cells of each level cover `K` and the cells
of a deep level are uniformly small. If `μ` vanishes off `K`, cells of one level overlap in
`μ`- and `ν`-null sets and `μ (T s) ≤ c * ν (T s)` for every word `s`, then `μ U ≤ c * ν U` for
every open `U`. -/
theorem le_mul_of_isOpen_of_cells {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {T : List Bool → Set X} {K : Set X} (hT : ∀ s, IsClosed (T s))
    (hchild : ∀ s, T s = T (false :: s) ∪ T (true :: s))
    (hcover : ∀ y ∈ K, ∀ k, ∃ s : List Bool, s.length = k ∧ y ∈ T s)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ s : List Bool, s.length = k →
      ∀ y ∈ T s, ∀ z ∈ T s, dist y z < ε)
    {μ ν : Measure X} (hμ : μ Kᶜ = 0)
    (hnμ : ∀ s t : List Bool, s.length = t.length → s ≠ t → μ (T s ∩ T t) = 0)
    (hnν : ∀ s t : List Bool, s.length = t.length → s ≠ t → ν (T s ∩ T t) = 0)
    {c : ENNReal} (hle : ∀ s, μ (T s) ≤ c * ν (T s)) {U : Set X} (hU : IsOpen U) :
    μ U ≤ c * ν U := by
  calc μ U = μ (U ∩ K) := (measure_inter_conull hμ).symm
    _ ≤ μ (⋃ k, ⋃ s ∈ {s : List Bool | s.length = k ∧ T s ⊆ U}, T s) :=
      measure_mono (inter_subset_iUnion_biUnion_cells_subset hcover hsmall hU)
    _ ≤ c * ν U := le_of_tendsto' (tendsto_measure_iUnion_atTop
      (monotone_biUnion_cells_subset hchild U)) (measure_biUnion_cells_subset_le hT hnμ hnν hle U)

section Cells

variable [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₁] [NullSingletonClass ρ₂]
  (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂) (M₀ : MState ρ₁ ρ₂)

/-- The domain cell of a word. -/
def dcell (s : List Bool) : Set (Fin n → ℝ) :=
  (mseq hp₁ hp₂ M₀ s.length).χ₁ '' (box (mseq hp₁ hp₂ M₀ s.length).cut s).set

/-- The target cell of a word. -/
def tcell (s : List Bool) : Set (Fin n → ℝ) :=
  (mseq hp₁ hp₂ M₀ s.length).χ₂ '' (box (mseq hp₁ hp₂ M₀ s.length).cut s).set

theorem cell_eq (J : ℕ) {s : List Bool} (hs : s.length ≤ (mseq hp₁ hp₂ M₀ J).K) :
    (mseq hp₁ hp₂ M₀ J).χ₁ '' (box (mseq hp₁ hp₂ M₀ J).cut s).set = dcell hp₁ hp₂ M₀ s ∧
      (mseq hp₁ hp₂ M₀ J).χ₂ '' (box (mseq hp₁ hp₂ M₀ J).cut s).set = tcell hp₁ hp₂ M₀ s := by
  rcases le_total J s.length with hJ | hJ
  · have := (mseq_frozen hp₁ hp₂ M₀ hJ).2 s hs
    exact ⟨this.1.symm, this.2.symm⟩
  · exact (mseq_frozen hp₁ hp₂ M₀ hJ).2 s (le_mseq_K hp₁ hp₂ M₀ _)

/-- The limit homeomorphism. -/
noncomputable def limHomeo : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := (mseq_cells hp₁ hp₂ M₀).homeo

theorem limHomeo_image (s : List Bool) :
    limHomeo hp₁ hp₂ M₀ '' dcell hp₁ hp₂ M₀ s = tcell hp₁ hp₂ M₀ s := by
  have hs : s.length ≤ (mseq hp₁ hp₂ M₀ (s.length + 1)).K :=
    (Nat.le_succ _).trans (le_mseq_K hp₁ hp₂ M₀ _)
  have := (mseq_cells hp₁ hp₂ M₀).homeo_image (mseq_frozen_word hp₁ hp₂ M₀ s.length hs)
  rw [(cell_eq hp₁ hp₂ M₀ _ hs).1, (cell_eq hp₁ hp₂ M₀ _ hs).2] at this
  exact this

theorem limHomeo_preimage (s : List Bool) :
    limHomeo hp₁ hp₂ M₀ ⁻¹' tcell hp₁ hp₂ M₀ s = dcell hp₁ hp₂ M₀ s := by
  rw [← limHomeo_image hp₁ hp₂ M₀ s, preimage_image_eq _ (limHomeo hp₁ hp₂ M₀).injective]

theorem limHomeo_of_not_mem {x : Fin n → ℝ} (hx : x ∉ cubeIoo) : limHomeo hp₁ hp₂ M₀ x = x :=
  (mseq_cells hp₁ hp₂ M₀).homeo_of_not_mem hx

theorem isClosed_tcell (s : List Bool) : IsClosed (tcell hp₁ hp₂ M₀ s) :=
  (mseq hp₁ hp₂ M₀ s.length).χ₂.isClosedMap _ (BoxC.isClosed_set _)

theorem isClosed_dcell (s : List Bool) : IsClosed (dcell hp₁ hp₂ M₀ s) :=
  (mseq hp₁ hp₂ M₀ s.length).χ₁.isClosedMap _ (BoxC.isClosed_set _)

/-- Mass comparison for a single cell. -/
theorem cell_ratio (s : List Bool) :
    ρ₁ (dcell hp₁ hp₂ M₀ s) ≤ 2 * ρ₂ (tcell hp₁ hp₂ M₀ s) ∧
      ρ₂ (tcell hp₁ hp₂ M₀ s) ≤ 2 * ρ₁ (dcell hp₁ hp₂ M₀ s) := by
  have hI := (mseq hp₁ hp₂ M₀ s.length).inv
  have hs := le_mseq_K hp₁ hp₂ M₀ s.length
  have h2 : ENNReal.ofReal (cst s.length) ≤ 2 := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (cst_le_two _)
  have hc : 0 ≤ cst s.length := (zero_le_one).trans (one_le_cst _)
  constructor
  · exact (le_ofReal_mul_of_real hc (hI.le₁ s hs)).trans (mul_le_mul_of_nonneg_right h2 bot_le)
  · exact (le_ofReal_mul_of_real hc (hI.le₂ s hs)).trans (mul_le_mul_of_nonneg_right h2 bot_le)

/-- Two boxes of the same level meet in the boundary of the first. -/
theorem box_inter_subset_bdry {cut : List Bool → ℝ} {K : ℕ} (hv : Valid (n := n) cut K)
    {s t : List Bool} (hl : s.length = t.length) (ht : t.length ≤ K) (hst : s ≠ t) :
    (box (n := n) cut s).set ∩ (box cut t).set ⊆ (box cut s).bdry := by
  rintro x ⟨hxs, hxt⟩
  refine ⟨hxs, fun hxi ↦ ?_⟩
  have hd := box_ioo_disjoint hv t s hl.symm (hl ▸ ht) (Ne.symm hst)
  exact Set.disjoint_left.1 (BoxC.disjoint_set_ioo (box_lt hv t ht) hd) hxt hxi

theorem tcell_inter_null {s t : List Bool} (hl : s.length = t.length) (hst : s ≠ t) :
    ρ₂ (tcell hp₁ hp₂ M₀ s ∩ tcell hp₁ hp₂ M₀ t) = 0 ∧
      ρ₁ (dcell hp₁ hp₂ M₀ s ∩ dcell hp₁ hp₂ M₀ t) = 0 := by
  set J := s.length
  have hI := (mseq hp₁ hp₂ M₀ J).inv
  have hK := le_mseq_K hp₁ hp₂ M₀ J
  have hsub := box_inter_subset_bdry hI.valid hl (hl ▸ hK) hst
  obtain ⟨hc1s, hc2s⟩ := cell_eq hp₁ hp₂ M₀ J (s := s) hK
  obtain ⟨hc1t, hc2t⟩ := cell_eq hp₁ hp₂ M₀ J (s := t) (hl ▸ hK)
  constructor
  · rw [← hc2s, ← hc2t, ← image_inter (mseq hp₁ hp₂ M₀ J).χ₂.injective]
    exact measure_mono_null (image_mono hsub) (hI.bd₂ s hK)
  · rw [← hc1s, ← hc1t, ← image_inter (mseq hp₁ hp₂ M₀ J).χ₁.injective]
    exact measure_mono_null (image_mono hsub) (hI.bd₁ s hK)

/-- A cell is the union of its two children. -/
theorem tcell_children (s : List Bool) :
    tcell hp₁ hp₂ M₀ s = tcell hp₁ hp₂ M₀ (false :: s) ∪ tcell hp₁ hp₂ M₀ (true :: s) := by
  have hK : s.length + 1 ≤ (mseq hp₁ hp₂ M₀ (s.length + 1)).K := le_mseq_K hp₁ hp₂ M₀ _
  have hI := (mseq hp₁ hp₂ M₀ (s.length + 1)).inv
  rw [← (cell_eq hp₁ hp₂ M₀ (s.length + 1) (s := s) (by omega)).2,
    ← (cell_eq hp₁ hp₂ M₀ (s.length + 1) (s := false :: s) (by simpa using hK)).2,
    ← (cell_eq hp₁ hp₂ M₀ (s.length + 1) (s := true :: s) (by simpa using hK)).2, ← image_union,
    box_cons_union hI.valid (by omega)]

/-- The cells of each level cover the cube. -/
theorem exists_tcell_mem {y : Fin n → ℝ} (hy : y ∈ Icc (0 : Fin n → ℝ) 1) (k : ℕ) :
    ∃ s : List Bool, s.length = k ∧ y ∈ tcell hp₁ hp₂ M₀ s := by
  have hI := (mseq hp₁ hp₂ M₀ k).inv
  set χ := (mseq hp₁ hp₂ M₀ k).χ₂
  have hz : χ.symm y ∈ Icc (0 : Fin n → ℝ) 1 := by
    by_cases hyc : y ∈ cubeIoo
    · have h := mapsTo_cubeIoo (χ := χ.symm)
        (fun x hx ↦ symm_eq_self_of_fix (hI.fix₂ x hx)) hyc
      exact ⟨fun i ↦ (h i (mem_univ i)).1.le, fun i ↦ (h i (mem_univ i)).2.le⟩
    · rw [symm_eq_self_of_fix (hI.fix₂ y hyc)]; exact hy
  obtain ⟨s, hs, hzs⟩ := exists_mem_box hI.valid hz k (le_mseq_K hp₁ hp₂ M₀ k)
  refine ⟨s, hs, ?_⟩
  rw [← (cell_eq hp₁ hp₂ M₀ k (s := s) (hs ▸ le_mseq_K hp₁ hp₂ M₀ k)).2]
  exact ⟨χ.symm y, hzs, by simp [χ]⟩

/-- Cells of a deep level are small. -/
theorem exists_level_tcell_small {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ s : List Bool, s.length = k →
      ∀ y ∈ tcell hp₁ hp₂ M₀ s, ∀ z ∈ tcell hp₁ hp₂ M₀ s, dist y z < ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(mseq hp₁ hp₂ M₀ (j + 1)).K, fun s hs y hy z hz ↦ ?_⟩
  rw [← (cell_eq hp₁ hp₂ M₀ (j + 1) hs.le).2] at hy hz
  exact ((mseq_next hp₁ hp₂ M₀ j).2.2.2 s hs).2 y hy z hz |>.trans hj

theorem map_limHomeo_apply (S : Set (Fin n → ℝ)) :
    ρ₁.map (limHomeo hp₁ hp₂ M₀) S = ρ₁ (limHomeo hp₁ hp₂ M₀ ⁻¹' S) := by
  have := MeasurableEquiv.map_apply (μ := ρ₁) (limHomeo hp₁ hp₂ M₀).toMeasurableEquiv S
  simpa using this

theorem limHomeo_preimage_compl_subset :
    limHomeo hp₁ hp₂ M₀ ⁻¹' (Icc (0 : Fin n → ℝ) 1)ᶜ ⊆ (Icc (0 : Fin n → ℝ) 1)ᶜ := by
  intro x hx hxQ
  apply hx
  by_cases hxc : x ∈ cubeIoo
  · have h := mapsTo_cubeIoo (χ := limHomeo hp₁ hp₂ M₀)
      (fun y hy ↦ limHomeo_of_not_mem hp₁ hp₂ M₀ hy) hxc
    exact ⟨fun i ↦ (h i (mem_univ i)).1.le, fun i ↦ (h i (mem_univ i)).2.le⟩
  · rw [limHomeo_of_not_mem hp₁ hp₂ M₀ hxc]; exact hxQ

/-- **Comparison on open sets.** -/
theorem le_two_mul_of_isOpen (hsupp₁ : ρ₁ (Icc (0 : Fin n → ℝ) 1)ᶜ = 0)
    (hsupp₂ : ρ₂ (Icc (0 : Fin n → ℝ) 1)ᶜ = 0) {U : Set (Fin n → ℝ)} (hU : IsOpen U) :
    ρ₁.map (limHomeo hp₁ hp₂ M₀) U ≤ 2 * ρ₂ U ∧ ρ₂ U ≤ 2 * ρ₁.map (limHomeo hp₁ hp₂ M₀) U := by
  set T := tcell hp₁ hp₂ M₀
  have hmapT : ∀ s, ρ₁.map (limHomeo hp₁ hp₂ M₀) (T s) = ρ₁ (dcell hp₁ hp₂ M₀ s) := fun s ↦ by
    rw [map_limHomeo_apply, limHomeo_preimage]
  have hnull₁ : ∀ s t : List Bool, s.length = t.length → s ≠ t →
      ρ₁.map (limHomeo hp₁ hp₂ M₀) (T s ∩ T t) = 0 := fun s t hl hst ↦ by
    rw [map_limHomeo_apply, preimage_inter, limHomeo_preimage, limHomeo_preimage]
    exact (tcell_inter_null hp₁ hp₂ M₀ hl hst).2
  have hnull₂ : ∀ s t : List Bool, s.length = t.length → s ≠ t → ρ₂ (T s ∩ T t) = 0 :=
    fun s t hl hst ↦ (tcell_inter_null hp₁ hp₂ M₀ hl hst).1
  have hsuppH : ρ₁.map (limHomeo hp₁ hp₂ M₀) (Icc (0 : Fin n → ℝ) 1)ᶜ = 0 := by
    rw [map_limHomeo_apply]
    exact measure_mono_null (limHomeo_preimage_compl_subset hp₁ hp₂ M₀) hsupp₁
  have key := @le_mul_of_isOpen_of_cells _ _ _ _ T _ (isClosed_tcell hp₁ hp₂ M₀)
    (tcell_children hp₁ hp₂ M₀) (fun _ hy k ↦ exists_tcell_mem hp₁ hp₂ M₀ hy k)
    (fun _ hε ↦ exists_level_tcell_small hp₁ hp₂ M₀ hε)
  exact ⟨key hsuppH hnull₁ hnull₂ (fun s ↦ by rw [hmapT]; exact (cell_ratio hp₁ hp₂ M₀ s).1) hU,
    key hsupp₂ hnull₂ hnull₁ (fun s ↦ by rw [hmapT]; exact (cell_ratio hp₁ hp₂ M₀ s).2) hU⟩

end Cells

/-- The initial state: identity charts at level `0`. -/
theorem inv_zero (hbd₁ : ρ₁ (Icc (0 : Fin n → ℝ) 1 \ cubeIoo) = 0)
    (hbd₂ : ρ₂ (Icc (0 : Fin n → ℝ) 1 \ cubeIoo) = 0)
    (hmass : ρ₁ (Icc (0 : Fin n → ℝ) 1) = ρ₂ (Icc (0 : Fin n → ℝ) 1)) :
    Inv ρ₁ ρ₂ (fun _ ↦ 0) (Homeomorph.refl _) (Homeomorph.refl _) 0 := by
  have hnil : ∀ s : List Bool, s.length ≤ 0 → s = [] := fun s hs ↦ List.eq_nil_of_length_eq_zero
    (Nat.le_zero.1 hs)
  have hbdry : (box (n := n) (fun _ ↦ 0) []).bdry = Icc (0 : Fin n → ℝ) 1 \ cubeIoo := by
    show (box (n := n) (fun _ ↦ 0) []).set \ (box (n := n) (fun _ ↦ 0) []).ioo = _
    rw [box_nil_ioo]; rfl
  refine ⟨fun s hs ↦ absurd hs (Nat.not_lt_zero _), fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hnil s hs, show ⇑(Homeomorph.refl (Fin n → ℝ)) = id from rfl, image_id, hbdry]
    exact hbd₁
  · rw [hnil s hs, show ⇑(Homeomorph.refl (Fin n → ℝ)) = id from rfl, image_id, hbdry]
    exact hbd₂
  · rw [hnil s hs]; simp [box, BoxC.set, cst_zero, measureReal_def, hmass]
  · rw [hnil s hs]; simp [box, BoxC.set, cst_zero, measureReal_def, hmass]

/-- **OU≈ on the cube.** Two finite measures without atoms on the closed unit cube, positive on
nonempty open subsets of the open cube, null on its boundary and of equal mass: there is a
homeomorphism, the identity off the open cube, carrying the first to a measure equivalent to the
second (same null sets). -/
theorem exists_homeomorph_absolutelyContinuous_cube [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    [NullSingletonClass ρ₁] [NullSingletonClass ρ₂] (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂)
    (hsupp₁ : ρ₁ (Icc (0 : Fin n → ℝ) 1)ᶜ = 0) (hsupp₂ : ρ₂ (Icc (0 : Fin n → ℝ) 1)ᶜ = 0)
    (hbd₁ : ρ₁ (Icc (0 : Fin n → ℝ) 1 \ cubeIoo) = 0)
    (hbd₂ : ρ₂ (Icc (0 : Fin n → ℝ) 1 \ cubeIoo) = 0)
    (hmass : ρ₁ (Icc (0 : Fin n → ℝ) 1) = ρ₂ (Icc (0 : Fin n → ℝ) 1)) :
    ∃ H : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∀ x, x ∉ cubeIoo → H x = x) ∧
      ρ₁.map H ≪ ρ₂ ∧ ρ₂ ≪ ρ₁.map H := by
  set M₀ : MState ρ₁ ρ₂ := ⟨0, fun _ ↦ 0, Homeomorph.refl _, Homeomorph.refl _,
    inv_zero hbd₁ hbd₂ hmass⟩
  refine ⟨limHomeo hp₁ hp₂ M₀, fun x hx ↦ limHomeo_of_not_mem hp₁ hp₂ M₀ hx, ?_, ?_⟩
  · exact absolutelyContinuous_of_le_two_mul_open fun U hU ↦
      (le_two_mul_of_isOpen hp₁ hp₂ M₀ hsupp₁ hsupp₂ hU).1
  · exact absolutelyContinuous_of_le_two_mul_open fun U hU ↦
      (le_two_mul_of_isOpen hp₁ hp₂ M₀ hsupp₁ hsupp₂ hU).2

end OxtobyUlam
