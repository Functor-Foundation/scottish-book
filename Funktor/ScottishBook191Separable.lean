/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«191»
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import FormalConjecturesForMathlib.Probability.CDF.IntegralTransform
import FormalConjecturesForMathlib.MeasureTheory.Measure.Lebesgue.BinaryDigits
import FormalConjecturesForMathlib.MeasureTheory.MeasurableSpace.AeGenerateFrom

/-!
# Scottish Book Problem 191, separable case: a base exists

Plan (`blueprint/191sep.md` in the Funktor notes, our words). Let `L₀, L₁, …` enumerate the
countable dense class and `s x = (1_{L_k}(x))_k ∈ {0,1}^ℕ`. Convexity and density make the law of
`s` atomless. A Borel embedding `e` of `{0,1}^ℕ` into `ℝ` and the distribution function `F` of
`Y = e ∘ s` give `φ = F ∘ Y`, uniformly distributed on `[0,1)` (probability integral transform).
The binary digit sets `Bₙ = {φ has digit 1 at place n}` are independent with measure `1/2`
(doubling map), `φ` is a.e. the sum of its digits, `Y` is a.e. a function of `φ`, and every `L_k`
is a function of `Y`; finally sets that are a.e. equal to a set of `σ(B)` form a σ-algebra closed
under approximation in measure (Borel–Cantelli), so it contains all measurable sets.

The general pieces live in the library: `ProbabilityTheory.map_cdf_eq_of_continuous`,
`Real.volume_biInter_binaryDigitSet`, `MeasureTheory.aeGenerateFrom`.

Main result: `scottish_book_191_separable` (same type as the variant).
-/

open MeasureTheory MeasurableSpace ProbabilityTheory Set Filter Topology

namespace Funktor.ScottishBook191Separable

/- ### The separable case -/

open _root_.ScottishBook191 in
/-- **Problem 191, separable case**: every convex separable probability measure has a base. -/
theorem scottish_book_191_separable (X : Type) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hc : IsConvex μ) (hs : IsSeparableMeasure μ) : ∃ B, IsBase μ B := by
  classical
  obtain ⟨D, hDc, hDm, hD⟩ := hs
  have hDne : D.Nonempty := by
    obtain ⟨L, hL, -⟩ := hD ∅ MeasurableSet.empty 1 one_pos
    exact ⟨L, hL⟩
  obtain ⟨L, rfl⟩ := hDc.exists_eq_range hDne
  have hLm : ∀ k, MeasurableSet (L k) := fun k ↦ hDm _ ⟨k, rfl⟩
  -- the coding map
  set s : X → ℕ → Bool := fun x k ↦ decide (x ∈ L k) with hsdef
  have hsm : Measurable s := by
    refine measurable_pi_lambda _ fun k ↦ measurable_to_countable' fun b ↦ ?_
    cases b
    · convert (hLm k).compl using 1
      ext x
      simp [s]
    · convert hLm k using 1
      ext x
      simp [s]
  -- its law has no atoms
  have hatom : ∀ ω, μ (s ⁻¹' {ω}) = 0 := by
    intro ω
    by_contra hpos
    have hpos' : 0 < μ (s ⁻¹' {ω}) := pos_iff_ne_zero.2 hpos
    have hFm : MeasurableSet (s ⁻¹' {ω}) := hsm (measurableSet_singleton ω)
    obtain ⟨B', hB'F, hB'm, hB'0, hB'lt⟩ := hc _ hFm hpos'
    have hdiff : 0 < μ (s ⁻¹' {ω} \ B') := by
      rw [measure_sdiff hB'F hB'm.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_pos_of_lt hB'lt
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      hD B' hB'm (min (μ B') (μ (s ⁻¹' {ω} \ B'))) (lt_min hB'0 hdiff)
    cases hω : ω k
    · have hsub : B' ⊆ symmDiff B' (L k) := fun x hx ↦ by
        refine Set.mem_symmDiff.2 (Or.inl ⟨hx, fun hxL ↦ ?_⟩)
        have hx' : s x = ω := hB'F hx
        have : s x k = true := by simp [s, hxL]
        rw [hx', hω] at this
        exact Bool.false_ne_true this
      exact absurd (hk.trans_le (min_le_left _ _)) (not_lt.2 (measure_mono hsub))
    · have hsub : s ⁻¹' {ω} \ B' ⊆ symmDiff B' (L k) := fun x hx ↦ by
        refine Set.mem_symmDiff.2 (Or.inr ⟨?_, hx.2⟩)
        have hx' : s x = ω := hx.1
        have : s x k = true := by rw [hx', hω]
        simpa [s] using this
      exact absurd (hk.trans_le (min_le_right _ _)) (not_lt.2 (measure_mono hsub))
  -- a Borel embedding into the line
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (ℕ → Bool)
  set Y : X → ℝ := e ∘ s with hYdef
  have hYm : Measurable Y := he.measurable.comp hsm
  set ρ := μ.map Y with hρdef
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hYm.aemeasurable
  have hρ : ∀ y, ρ {y} = 0 := by
    intro y
    rw [hρdef, Measure.map_apply hYm (measurableSet_singleton y)]
    by_cases hy : ∃ ω, e ω = y
    · obtain ⟨ω, rfl⟩ := hy
      have : Y ⁻¹' {e ω} = s ⁻¹' {ω} := by
        ext x
        simp [Y, he.injective.eq_iff]
      rw [this, hatom]
    · have : Y ⁻¹' {y} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hy ⟨s x, hx⟩
      rw [this, measure_empty]
  -- the uniformly distributed variable
  have hcF : Continuous (cdf ρ) := (haveI : NullSingletonClass ρ := ⟨hρ⟩; continuous_cdf ρ)
  set φ : X → ℝ := fun x ↦ cdf ρ (Y x) with hφdef
  have hφm : Measurable φ := (monotone_cdf ρ).measurable.comp hYm
  have hmapφ : μ.map φ = volume.restrict (Ico 0 1) := by
    rw [show φ = cdf ρ ∘ Y from rfl, ← Measure.map_map (monotone_cdf ρ).measurable hYm]
    exact map_cdf_eq_of_continuous ρ hcF
  have hμφ : ∀ S, MeasurableSet S → μ (φ ⁻¹' S) = volume (S ∩ Ico 0 1) := fun S hS ↦ by
    rw [← Measure.map_apply hφm hS, hmapφ, Measure.restrict_apply hS]
  -- the base: binary digits of `φ`
  set Bn : ℕ → Set X := fun n ↦ φ ⁻¹' Real.binaryDigitSet n with hBn
  refine ⟨range Bn, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hφm (Real.measurableSet_binaryDigitSet n)
  · intro S hS
    have hidx : ∀ A ∈ S, ∃ n, Bn n = A := fun A hA ↦ hS hA
    choose! idx hidx using hidx
    set T := S.image idx with hT
    have hST : S = T.image Bn := by
      ext A
      simp only [Finset.mem_image, hT]
      constructor
      · intro hA
        exact ⟨idx A, ⟨A, hA, rfl⟩, hidx A hA⟩
      · rintro ⟨n, ⟨A', hA', rfl⟩, rfl⟩
        rw [hidx A' hA']
        exact hA'
    have hinj : Set.InjOn Bn T := by
      intro n hn m hm hnm
      simp only [hT, Finset.coe_image, mem_image, Finset.mem_coe] at hn hm
      obtain ⟨A, hA, rfl⟩ := hn
      obtain ⟨A', hA', rfl⟩ := hm
      rw [hidx A hA, hidx A' hA'] at hnm
      rw [hnm]
    have h1 : ∀ n, μ (Bn n) = 2⁻¹ := fun n ↦ by
      rw [hμφ _ (Real.measurableSet_binaryDigitSet n)]
      simpa using Real.volume_biInter_binaryDigitSet {n}
    rw [hST, Finset.set_biInter_finset_image, Finset.prod_image hinj]
    simp_rw [h1]
    rw [Finset.prod_const,
      show (⋂ n ∈ T, Bn n) = φ ⁻¹' (⋂ n ∈ T, Real.binaryDigitSet n) by simp [Bn, preimage_iInter₂],
      hμφ _ (Finset.measurableSet_biInter _ fun n _ ↦ Real.measurableSet_binaryDigitSet n), Real.volume_biInter_binaryDigitSet]
  · -- every measurable set is a.e. in the σ-algebra generated by the digit sets
    set G := range Bn with hG
    have hψm : Measurable[generateFrom G] fun x ↦ Real.ofDigits (Real.digits (φ x) 2) :=
      Real.measurable_ofDigits_digits_two (m := generateFrom G) φ fun n ↦
        measurableSet_generateFrom ⟨n, rfl⟩
    have hae : ∀ᵐ x ∂μ, φ x ∈ Ico (0 : ℝ) 1 := by
      have : μ (φ ⁻¹' (Ico 0 1)ᶜ) = 0 := by
        rw [hμφ _ measurableSet_Ico.compl, compl_inter_self, measure_empty]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
      simpa using hx
    have hpre : ∀ S, MeasurableSet S → MeasurableSet[aeGenerateFrom μ G] (φ ⁻¹' S) := fun S hS ↦ by
      refine ⟨(fun x ↦ Real.ofDigits (Real.digits (φ x) 2)) ⁻¹' S, hψm hS, ?_⟩
      filter_upwards [hae] with x hx
      change (φ x ∈ S) = (Real.ofDigits (Real.digits (φ x) 2) ∈ S)
      rw [Real.ofDigits_digits (by norm_num) hx]
    have hY : ∀ T, MeasurableSet T → MeasurableSet[aeGenerateFrom μ G] (Y ⁻¹' T) := by
      have hle : MeasurableSpace.comap Y inferInstance ≤ aeGenerateFrom μ G := by
        rw [MeasurableSpace.comap_le_iff_le_map]
        refine le_trans (le_of_eq BorelSpace.measurable_eq) ?_
        rw [borel_eq_generateFrom_Iic]
        refine generateFrom_le ?_
        rintro _ ⟨y, rfl⟩
        change MeasurableSet[aeGenerateFrom μ G] (Y ⁻¹' Iic y)
        refine measurableSet_aeGenerateFrom_of_ae_eq ?_ (hpre (Iic (cdf ρ y)) measurableSet_Iic)
        refine ae_eq_of_subset_of_measure_ge (fun x hx ↦ (monotone_cdf ρ) hx) ?_
          (hYm measurableSet_Iic).nullMeasurableSet (measure_ne_top _ _)
        rw [show φ ⁻¹' Iic (cdf ρ y) = φ ⁻¹' Iic (cdf ρ y) from rfl,
          hμφ _ measurableSet_Iic, Real.volume_Iic_inter_Ico (cdf_nonneg ρ y) (cdf_le_one ρ y),
          ← Measure.map_apply hYm measurableSet_Iic, ← hρdef, ofReal_cdf]
      intro T hT
      exact hle _ ⟨T, hT, rfl⟩
    have hL : ∀ k, MeasurableSet[aeGenerateFrom μ G] (L k) := by
      intro k
      have hcyl : MeasurableSet ((fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true}) :=
        measurable_pi_apply k (measurableSet_singleton true)
      have : L k = Y ⁻¹' (e '' ((fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true})) := by
        ext x
        simp [Y, he.injective.mem_set_image, s]
      rw [this]
      exact hY _ (he.measurableSet_image.2 hcyl)
    intro A hA
    have hAM : MeasurableSet[aeGenerateFrom μ G] A := measurableSet_aeGenerateFrom_of_approx fun ε hε ↦ by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hD A hA ε hε
      exact ⟨L k, hL k, hk⟩
    obtain ⟨C, hC, hAC⟩ := hAM
    exact ⟨C, hC, measure_symmDiff_eq_zero_iff.2 hAC⟩

/-- The variant of the statement, by the same proof (`rfl` check of the type). -/
theorem scottish_book_191_variants_separable :
    type_of% @ScottishBook191.scottish_book_191.variants.separable :=
  scottish_book_191_separable

end Funktor.ScottishBook191Separable
