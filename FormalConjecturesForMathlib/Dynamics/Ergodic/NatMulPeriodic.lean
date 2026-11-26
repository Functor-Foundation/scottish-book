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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Dilations of periodic sets and functions: `f (n x)` for `n = 1, 2, 3, …`

For a measurable `1`-periodic set `E ⊆ ℝ`, almost every `x` has `n x ∈ E` for infinitely many `n`
if `E` has positive measure (`Real.ae_frequently_natCast_mul_mem`), and for no `n ≥ 1` if `E` is
null (`Real.ae_forall_natCast_mul_notMem`). The first statement is ergodicity of doubling on the
circle (`AddCircle.ergodic_nsmul`): if `y ∈ A_N = {y | ∀ n ≥ N, n • y ∉ A}` then `2 • y ∈ A_N`, so
`A_N` is null or conull, and it cannot be conull because `(N + 2) • ·` preserves measure.
On the unit circle this gives `UnitAddCircle.ae_frequently_nsmul_coe_mem`; a measurable
`1`-periodic set comes from a measurable set of the circle
(`UnitAddCircle.exists_measurableSet_coe_mem_iff`) of measure equal to that of `E ∩ [0, 1]`
(`UnitAddCircle.volume_eq_volume_inter_Icc`).

As a consequence (Banach's theorem, Problem 162 of the Scottish Book): for a measurable
`1`-periodic `f : ℝ → ℝ`, almost everywhere `limsup f (n x)` and `liminf f (n x)` are the
essential supremum and infimum of `f` on `[0, 1]`, taken in `EReal`
(`Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf`), also for Lebesgue measurable `f`
(`Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_nullMeasurable`), which agrees on
`[0, 1]` a.e. with a measurable `1`-periodic function
(`MeasureTheory.NullMeasurable.exists_measurable_periodic_volume_inter_Icc_eq_zero`) along almost
every sequence `n x` (`Function.Periodic.ae_forall_natCast_mul_eq`). The step from
the two statements about sets to limsup and liminf holds for any measure, filter and family of
sequences (`MeasureTheory.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_forall_measurableSet`).

## Main statements

* `AddCircle.volume_setOf_forall_nsmul_notMem_eq_zero`
* `Real.ae_frequently_natCast_mul_mem`, `Function.Periodic.ae_frequently_natCast_mul_mem`
* `Real.ae_forall_natCast_mul_notMem`
* `MeasureTheory.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_forall_measurableSet`
* `Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf`
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)]

/-- If `A` has positive measure on the circle, then for every `N` almost every `y` has
`n • y ∈ A` for some `n ≥ N`. -/
theorem volume_setOf_forall_nsmul_notMem_eq_zero {A : Set (AddCircle T)} (hA : MeasurableSet A)
    (hpos : volume A ≠ 0) (N : ℕ) : volume {y : AddCircle T | ∀ n ≥ N, n • y ∉ A} = 0 := by
  set B := {y : AddCircle T | ∀ n ≥ N, n • y ∉ A} with hBdef
  have hB : MeasurableSet B := by
    have : B = ⋂ n : ℕ, ⋂ (_ : n ≥ N), (fun y : AddCircle T ↦ n • y) ⁻¹' Aᶜ := by
      ext y
      simp [hBdef]
    rw [this]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurable_const_smul n hA.compl
  have hsub : B ⊆ (fun y : AddCircle T ↦ 2 • y) ⁻¹' B := by
    intro y hy n hn
    change n • (2 • y) ∉ A
    rw [smul_smul]
    exact hy (n * 2) (by omega)
  rcases (ergodic_nsmul (T := T) one_lt_two).ae_empty_or_univ_of_ae_le_preimage
    hB.nullMeasurableSet hsub.eventuallyLE with h | h
  · exact (measure_congr h).trans measure_empty
  · exfalso
    have hc : volume Bᶜ = 0 := ae_eq_univ.mp h
    have hmp := (ergodic_nsmul (T := T) (n := N + 2) (by omega)).toMeasurePreserving
    have hpre : (fun y : AddCircle T ↦ (N + 2) • y) ⁻¹' A ⊆ Bᶜ := fun y hy hyB ↦
      hyB (N + 2) (by omega) hy
    have := measure_mono_null hpre hc
    rw [hmp.measure_preimage hA.nullMeasurableSet] at this
    exact hpos this

end AddCircle

namespace UnitAddCircle

/-- Null sets of the unit circle have null preimages in `ℝ`. -/
theorem volume_preimage_coe_eq_zero {A : Set UnitAddCircle} (h0 : volume A = 0) :
    volume (((↑) : ℝ → UnitAddCircle) ⁻¹' A) = 0 := by
  have e : ((↑) : ℝ → UnitAddCircle) ⁻¹' A =
      ⋃ k : ℤ, (((↑) : ℝ → UnitAddCircle) ⁻¹' A ∩ Ioc (k : ℝ) (k + 1)) := by
    rw [← inter_iUnion, iUnion_Ioc_intCast, inter_univ]
  rw [e]
  refine measure_iUnion_null fun k ↦ ?_
  rw [← Measure.restrict_apply' measurableSet_Ioc]
  exact (UnitAddCircle.measurePreserving_mk (k : ℝ)).quasiMeasurePreserving.preimage_null h0

/-- A measurable `1`-periodic set `E ⊆ ℝ` is the preimage of a measurable set of the unit
circle. -/
theorem exists_measurableSet_coe_mem_iff {E : Set ℝ} (hE : MeasurableSet E)
    (hper : ∀ x, x + 1 ∈ E ↔ x ∈ E) :
    ∃ A : Set UnitAddCircle, MeasurableSet A ∧ ∀ x : ℝ, (x : UnitAddCircle) ∈ A ↔ x ∈ E := by
  have hP : Function.Periodic (fun x : ℝ ↦ x ∈ E) 1 := fun x ↦ propext (hper x)
  refine ⟨(fun y ↦ (AddCircle.equivIco 1 0 y : ℝ)) ⁻¹' E,
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable) hE, fun x ↦ ?_⟩
  rw [mem_preimage, AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract]
  exact Iff.of_eq (by simpa using hP.sub_int_mul_eq (x := x) ⌊x⌋)

/-- The measure of a measurable set of the unit circle is the measure on `[0, 1]` of its
preimage in `ℝ`. -/
theorem volume_eq_volume_inter_Icc {A : Set UnitAddCircle} (hA : MeasurableSet A) {E : Set ℝ}
    (h : ∀ x : ℝ, (x : UnitAddCircle) ∈ A ↔ x ∈ E) : volume A = volume (E ∩ Icc 0 1) := by
  rw [AddCircle.add_projection_respects_measure (T := 1) 0 hA, zero_add,
    show ((↑) : ℝ → UnitAddCircle) ⁻¹' A = E from Set.ext h,
    measure_congr ((ae_eq_refl E).inter Ioc_ae_eq_Icc)]

/-- If `A` has positive measure on the unit circle, then for almost every `x : ℝ` we have
`n • x ∈ A` for infinitely many `n`. -/
theorem ae_frequently_nsmul_coe_mem {A : Set UnitAddCircle} (hA : MeasurableSet A)
    (hpos : volume A ≠ 0) : ∀ᵐ x : ℝ, ∃ᶠ n : ℕ in atTop, n • (x : UnitAddCircle) ∈ A := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ ∃ᶠ n : ℕ in atTop, n • (x : UnitAddCircle) ∈ A} ⊆
      ⋃ N : ℕ, ((↑) : ℝ → UnitAddCircle) ⁻¹' {y | ∀ n ≥ N, n • y ∉ A} := by
    intro x hx
    simp only [mem_ofPred_eq, not_frequently, eventually_atTop] at hx
    obtain ⟨N, hN⟩ := hx
    exact mem_iUnion.mpr ⟨N, hN⟩
  exact measure_mono_null hsub (measure_iUnion_null fun N ↦ volume_preimage_coe_eq_zero
    (AddCircle.volume_setOf_forall_nsmul_notMem_eq_zero hA hpos N))

end UnitAddCircle

namespace Real

/-- A `1`-periodic set of positive measure is hit infinitely often: for almost every `x`,
`n x ∈ E` for infinitely many `n`. -/
theorem ae_frequently_natCast_mul_mem {E : Set ℝ} (hE : MeasurableSet E)
    (hper : ∀ x, x + 1 ∈ E ↔ x ∈ E) (hpos : 0 < volume (E ∩ Icc 0 1)) :
    ∀ᵐ x : ℝ, ∃ᶠ n : ℕ in atTop, (n : ℝ) * x ∈ E := by
  obtain ⟨A, hA, hcoe⟩ := UnitAddCircle.exists_measurableSet_coe_mem_iff hE hper
  have hvA : volume A ≠ 0 := by
    rw [UnitAddCircle.volume_eq_volume_inter_Icc hA hcoe]
    exact hpos.ne'
  refine (UnitAddCircle.ae_frequently_nsmul_coe_mem hA hvA).mono fun x hx ↦ hx.mono fun n hn ↦ ?_
  rwa [← AddCircle.coe_nsmul, hcoe, nsmul_eq_mul] at hn

/-- A `1`-periodic set that is null on `[0, 1]` is avoided: for almost every `x`, `n x ∉ E` for
every `n ≥ 1`. No measurability is needed. -/
theorem ae_forall_natCast_mul_notMem {E : Set ℝ}
    (hper : ∀ x, x + 1 ∈ E ↔ x ∈ E) (h0 : volume (E ∩ Icc 0 1) = 0) :
    ∀ᵐ x : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) * x ∉ E := by
  have hP : Function.Periodic (fun x : ℝ ↦ x ∈ E) 1 := fun x ↦ propext (hper x)
  have hnull : volume E = 0 := by
    have hsub : E ⊆ ⋃ k : ℤ, (· + (-(k : ℝ))) ⁻¹' (E ∩ Icc 0 1) := by
      intro x hx
      refine mem_iUnion.mpr ⟨⌊x⌋, ?_, ?_, ?_⟩
      · have := hP.sub_int_mul_eq (x := x) ⌊x⌋
        simp only [mul_one, eq_iff_iff] at this
        simpa [← sub_eq_add_neg] using this.mpr hx
      · dsimp only; linarith [Int.floor_le x]
      · dsimp only; linarith [Int.lt_floor_add_one x]
    exact measure_mono_null hsub (measure_iUnion_null fun k ↦ by
      rw [measure_preimage_add_right]; exact h0)
  refine ae_all_iff.mpr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall (by simp)
  · have h : volume ((fun x ↦ (n : ℝ) * x) ⁻¹' E) = 0 := by
      rw [Real.volume_preimage_mul_left (by positivity), hnull, mul_zero]
    exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun x hx _ ↦ hx

end Real

namespace MeasureTheory

variable {α γ ι : Type*} [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ}
  {g : α → ℝ} {u : γ → ι → α} {l : Filter ι}

/-- If every measurable set of values that `g` takes only on a `μ`-null set is eventually avoided
along `g ∘ u x` for `ν`-almost every `x`, then `limsup g (u x i) ≤ ess sup g` for `ν`-almost
every `x` (in `EReal`). -/
theorem ae_limsup_le_essSup_of_eventually_notMem
    (H : ∀ S : Set ℝ, MeasurableSet S → μ (g ⁻¹' S) = 0 → ∀ᵐ x ∂ν, ∀ᶠ i in l, g (u x i) ∉ S) :
    ∀ᵐ x ∂ν, limsup (fun i ↦ ((g (u x i) : ℝ) : EReal)) l ≤
      essSup (fun y ↦ ((g y : ℝ) : EReal)) μ := by
  have h0 : μ (g ⁻¹' {v : ℝ | essSup (fun y ↦ ((g y : ℝ) : EReal)) μ < v}) = 0 := by
    have := ae_le_essSup (f := fun y ↦ ((g y : ℝ) : EReal)) (μ := μ)
    rw [ae_iff] at this
    simpa [not_le] using this
  filter_upwards [H _ (measurableSet_lt measurable_const measurable_coe_real_ereal) h0] with x hx
  exact limsup_le_of_le (by isBoundedDefault) (hx.mono fun i hi ↦ not_lt.mp hi)

/-- Dual of `ae_limsup_le_essSup_of_eventually_notMem`: `ess inf g ≤ liminf g (u x i)`. -/
theorem ae_essInf_le_liminf_of_eventually_notMem
    (H : ∀ S : Set ℝ, MeasurableSet S → μ (g ⁻¹' S) = 0 → ∀ᵐ x ∂ν, ∀ᶠ i in l, g (u x i) ∉ S) :
    ∀ᵐ x ∂ν, essInf (fun y ↦ ((g y : ℝ) : EReal)) μ ≤
      liminf (fun i ↦ ((g (u x i) : ℝ) : EReal)) l := by
  have h0 : μ (g ⁻¹' {v : ℝ | (v : EReal) < essInf (fun y ↦ ((g y : ℝ) : EReal)) μ}) = 0 := by
    have := ae_essInf_le (f := fun y ↦ ((g y : ℝ) : EReal)) (μ := μ)
    rw [ae_iff] at this
    simpa [not_le] using this
  filter_upwards [H _ (measurableSet_lt measurable_coe_real_ereal measurable_const) h0] with x hx
  exact le_liminf_of_le (by isBoundedDefault) (hx.mono fun i hi ↦ not_lt.mp hi)

/-- If every measurable set of values that `g` takes on a set of positive `μ`-measure is visited
frequently along `g ∘ u x` for `ν`-almost every `x`, then `ess sup g ≤ limsup g (u x i)` for
`ν`-almost every `x` (in `EReal`). Only the sets `Ioi q`, `q : ℚ`, are used. -/
theorem ae_essSup_le_limsup_of_frequently_mem
    (H : ∀ S : Set ℝ, MeasurableSet S → μ (g ⁻¹' S) ≠ 0 → ∀ᵐ x ∂ν, ∃ᶠ i in l, g (u x i) ∈ S) :
    ∀ᵐ x ∂ν, essSup (fun y ↦ ((g y : ℝ) : EReal)) μ ≤
      limsup (fun i ↦ ((g (u x i) : ℝ) : EReal)) l := by
  have hq (q : ℚ) : ∀ᵐ x ∂ν, ((q : ℝ) : EReal) < essSup (fun y ↦ ((g y : ℝ) : EReal)) μ →
      ((q : ℝ) : EReal) ≤ limsup (fun i ↦ ((g (u x i) : ℝ) : EReal)) l := by
    by_cases hlt : ((q : ℝ) : EReal) < essSup (fun y ↦ ((g y : ℝ) : EReal)) μ
    · have hne : μ (g ⁻¹' Ioi (q : ℝ)) ≠ 0 := by
        intro h0
        refine (not_le.mpr hlt) (essSup_le_of_ae_le _ ?_)
        rw [EventuallyLE, ae_iff]
        convert h0 using 2
        ext y
        simp
      filter_upwards [H _ measurableSet_Ioi hne] with x hx _
      exact le_limsup_of_frequently_le' (hx.mono fun i hi ↦ (EReal.coe_lt_coe_iff.mpr hi).le)
    · exact Eventually.of_forall fun x h ↦ absurd h hlt
  filter_upwards [ae_all_iff.mpr hq] with x hx
  by_contra hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.mp (not_le.mp hlt)
  exact (not_le.mpr hq1) (hx q hq2)

/-- Dual of `ae_essSup_le_limsup_of_frequently_mem`: `liminf g (u x i) ≤ ess inf g`. -/
theorem ae_liminf_le_essInf_of_frequently_mem
    (H : ∀ S : Set ℝ, MeasurableSet S → μ (g ⁻¹' S) ≠ 0 → ∀ᵐ x ∂ν, ∃ᶠ i in l, g (u x i) ∈ S) :
    ∀ᵐ x ∂ν, liminf (fun i ↦ ((g (u x i) : ℝ) : EReal)) l ≤
      essInf (fun y ↦ ((g y : ℝ) : EReal)) μ := by
  have hq (q : ℚ) : ∀ᵐ x ∂ν, essInf (fun y ↦ ((g y : ℝ) : EReal)) μ < ((q : ℝ) : EReal) →
      liminf (fun i ↦ ((g (u x i) : ℝ) : EReal)) l ≤ ((q : ℝ) : EReal) := by
    by_cases hlt : essInf (fun y ↦ ((g y : ℝ) : EReal)) μ < ((q : ℝ) : EReal)
    · have hne : μ (g ⁻¹' Iio (q : ℝ)) ≠ 0 := by
        intro h0
        refine (not_le.mpr hlt) (le_essInf_of_ae_le _ ?_)
        rw [EventuallyLE, ae_iff]
        convert h0 using 2
        ext y
        simp
      filter_upwards [H _ measurableSet_Iio hne] with x hx _
      exact liminf_le_of_frequently_le' (hx.mono fun i hi ↦ (EReal.coe_lt_coe_iff.mpr hi).le)
    · exact Eventually.of_forall fun x h ↦ absurd h hlt
  filter_upwards [ae_all_iff.mpr hq] with x hx
  by_contra hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.mp (not_le.mp hlt)
  exact (not_le.mpr hq2) (hx q hq1)

/-- **Limsup and liminf along a.e.-generic sequences.** Suppose that for `ν`-almost every `x`,
the sequence `g (u x i)` eventually avoids every measurable set of values taken by `g` only on a
`μ`-null set, and frequently visits every measurable set of values taken on a set of positive
`μ`-measure. Then for `ν`-almost every `x`, `limsup g (u x i) = ess sup g` and
`liminf g (u x i) = ess inf g` (in `EReal`). -/
theorem ae_limsup_eq_essSup_and_liminf_eq_essInf_of_forall_measurableSet
    (H0 : ∀ S : Set ℝ, MeasurableSet S → μ (g ⁻¹' S) = 0 → ∀ᵐ x ∂ν, ∀ᶠ i in l, g (u x i) ∉ S)
    (H : ∀ S : Set ℝ, MeasurableSet S → μ (g ⁻¹' S) ≠ 0 → ∀ᵐ x ∂ν, ∃ᶠ i in l, g (u x i) ∈ S) :
    ∀ᵐ x ∂ν, limsup (fun i ↦ ((g (u x i) : ℝ) : EReal)) l =
        essSup (fun y ↦ ((g y : ℝ) : EReal)) μ ∧
      liminf (fun i ↦ ((g (u x i) : ℝ) : EReal)) l =
        essInf (fun y ↦ ((g y : ℝ) : EReal)) μ := by
  filter_upwards [ae_limsup_le_essSup_of_eventually_notMem H0,
    ae_essInf_le_liminf_of_eventually_notMem H0, ae_essSup_le_limsup_of_frequently_mem H,
    ae_liminf_le_essInf_of_frequently_mem H] with x h1 h2 h3 h4
  exact ⟨le_antisymm h1 h3, le_antisymm h4 h2⟩

end MeasureTheory

namespace MeasureTheory.NullMeasurable

/-- A Lebesgue measurable `f : ℝ → ℝ` agrees on `[0, 1]`, outside a null set, with a measurable
`1`-periodic function, namely `g ∘ Int.fract` for a measurable `g` equal to `f` almost
everywhere. -/
theorem exists_measurable_periodic_volume_inter_Icc_eq_zero {f : ℝ → ℝ}
    (hf : NullMeasurable f volume) : ∃ G : ℝ → ℝ, Measurable G ∧ Function.Periodic G 1 ∧
      volume ({x | f x ≠ G x} ∩ Icc 0 1) = 0 := by
  refine ⟨fun x ↦ hf.aemeasurable.mk f (Int.fract x),
    hf.aemeasurable.measurable_mk.comp measurable_fract, fun x ↦ by simp [Int.fract_add_one], ?_⟩
  have hN : volume {y : ℝ | f y ≠ hf.aemeasurable.mk f y} = 0 :=
    ae_iff.mp hf.aemeasurable.ae_eq_mk
  refine measure_mono_null (fun x ⟨hx, h0, h1⟩ ↦ ?_) (measure_union_null hN (measure_singleton 1))
  rcases h1.lt_or_eq with h1 | rfl
  · left
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0, h1⟩
    simpa [hfr] using hx
  · right; rfl

end MeasureTheory.NullMeasurable

namespace Function.Periodic

/-- Function form of `Real.ae_frequently_natCast_mul_mem`, for any target space: if a measurable
`1`-periodic `f` takes values in `S` on a subset of `[0, 1]` of positive measure, then almost
surely `f (n x) ∈ S` for infinitely many `n`. -/
theorem ae_frequently_natCast_mul_mem {β : Type*} [MeasurableSpace β] {f : ℝ → β}
    (hper : Periodic f 1) (hf : Measurable f) {S : Set β} (hS : MeasurableSet S)
    (hpos : 0 < volume {x ∈ Icc (0 : ℝ) 1 | f x ∈ S}) :
    ∀ᵐ x : ℝ, ∃ᶠ n : ℕ in atTop, f (n * x) ∈ S :=
  Real.ae_frequently_natCast_mul_mem (E := f ⁻¹' S) (hf hS) (fun x ↦ by simp [hper x])
    (by rwa [inter_comm])

/-- **Banach's theorem** (Problem 162 of the Scottish Book): for a measurable `1`-periodic
`f : ℝ → ℝ`, almost everywhere `limsup f (n x)` and `liminf f (n x)` are the essential supremum and
infimum of `f` on `[0, 1]` (in `EReal`). This is
`MeasureTheory.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_forall_measurableSet` for `u x n = n x`:
null sets of values are avoided by `Real.ae_forall_natCast_mul_notMem`, sets of positive measure are
visited infinitely often by `ae_frequently_natCast_mul_mem`. -/
theorem ae_limsup_eq_essSup_and_liminf_eq_essInf {f : ℝ → ℝ} (hper : Periodic f 1)
    (hf : Measurable f) :
    ∀ᵐ x : ℝ, limsup (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essSup (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) ∧
      liminf (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essInf (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) := by
  have hS (S : Set ℝ) (hS : MeasurableSet S) :
      volume.restrict (Icc (0 : ℝ) 1) (f ⁻¹' S) = volume {x ∈ Icc (0 : ℝ) 1 | f x ∈ S} := by
    rw [Measure.restrict_apply (hf hS)]
    congr 1
    ext x
    simp [and_comm]
  refine ae_limsup_eq_essSup_and_liminf_eq_essInf_of_forall_measurableSet (ν := volume)
    (μ := volume.restrict (Icc 0 1)) (g := f) (l := atTop) (u := fun x (n : ℕ) ↦ (n : ℝ) * x)
    (fun S hSm h0 ↦ ?_) (fun S hSm h ↦ ?_)
  · filter_upwards [Real.ae_forall_natCast_mul_notMem (E := f ⁻¹' S) (fun x ↦ by simp [hper x])
      (by rw [inter_comm, ← h0, hS S hSm]; rfl)] with x hx
    exact eventually_atTop.mpr ⟨1, hx⟩
  · exact hper.ae_frequently_natCast_mul_mem hf hSm
      (by rw [← hS S hSm]; exact pos_iff_ne_zero.mpr h)

/-- If `1`-periodic functions `f` and `G` agree on `[0, 1]` outside a null set, then for almost
every `x`, `f (n x) = G (n x)` for every `n ≥ 1`. -/
theorem ae_forall_natCast_mul_eq {β : Type*} {f G : ℝ → β} (hper : Periodic f 1)
    (hG : Periodic G 1) (h0 : volume ({x | f x ≠ G x} ∩ Icc 0 1) = 0) :
    ∀ᵐ x : ℝ, ∀ n : ℕ, 1 ≤ n → f (n * x) = G (n * x) :=
  (Real.ae_forall_natCast_mul_notMem (E := {x | f x ≠ G x})
    (fun x ↦ by simp only [mem_ofPred_eq, hper x, hG x]) h0).mono fun _ hx n hn ↦
    not_not.mp (hx n hn)

/-- **Banach's theorem** for Lebesgue measurable `f`: replace `f` by the Borel, `1`-periodic
`G = g ∘ fract`, where `g` is a Borel function equal to `f` almost everywhere. The set where
`f ≠ G` is `1`-periodic and null on `[0, 1]`, so by `Real.ae_forall_natCast_mul_notMem` almost
every `x` has `f (n x) = G (n x)` for all `n ≥ 1`; the essential bounds agree since `f = G` a.e. -/
theorem ae_limsup_eq_essSup_and_liminf_eq_essInf_of_nullMeasurable {f : ℝ → ℝ}
    (hper : Periodic f 1) (hf : NullMeasurable f volume) :
    ∀ᵐ x : ℝ, limsup (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essSup (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) ∧
      liminf (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essInf (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) := by
  obtain ⟨G, hGm, hGper, hE0⟩ := hf.exists_measurable_periodic_volume_inter_Icc_eq_zero
  have hae := hper.ae_forall_natCast_mul_eq hGper hE0
  have hfGae : (fun y ↦ ((f y : ℝ) : EReal)) =ᵐ[volume.restrict (Icc 0 1)]
      fun y ↦ ((G y : ℝ) : EReal) :=
    ae_restrict_of_ae (hae.mono fun x hx ↦ by simpa using congrArg ((↑) : ℝ → EReal) (hx 1 le_rfl))
  rw [essSup_congr_ae hfGae, essInf_congr_ae hfGae]
  filter_upwards [hae, hGper.ae_limsup_eq_essSup_and_liminf_eq_essInf hGm] with x hx hB
  have hev : ∀ᶠ n : ℕ in atTop, ((f (n * x) : ℝ) : EReal) = ((G (n * x) : ℝ) : EReal) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ by rw [hx n hn]⟩
  rw [Filter.limsup_congr hev, Filter.liminf_congr hev]
  exact hB

end Function.Periodic
