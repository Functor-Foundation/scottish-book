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
import FormalConjecturesForMathlib.MeasureTheory.MeasurableSpace.GenerateFromCountable
import FormalConjecturesForMathlib.MeasureTheory.Measure.SeparatedFamily

/-!
# Scottish Book Problem 191: a convex probability measure without a base

Plan (our words; blueprint in the Funktor notes, outside this repository; L1 and L4 are in the
library): on `X = (ℕ → Bool) ⊕ (ℝ → Bool)` take `μ = ½ (coins on ℕ) + ½ (coins on ℝ)`, which is
Maharam's example `2^ℵ₀ ⊕ 2^𝔠` (Mauldin, 2nd ed., p. 279); her classification of measure algebras is
not used. A base `B` would give, for the part `Y = range inr`, a set `C ∈ σ(B₀)` with `B₀ ⊆ B`
countable (L1); sets of `B \ B₀` are independent of `σ(B₀)` (L2), so their traces on the separable
part `range inl` are pairwise far apart, hence countably many are nontrivial (L4); then all
measurable sets would be a.e. in a countably generated σ-algebra (L3), which the uncountably many
coordinate sets on `Y` contradict (L4, L5). Convexity of `μ` comes from L6 and L7.

Main results: `not_isBase_μ0` and `scottish_book_191` (same type as the statement).
-/

open MeasureTheory MeasurableSpace ProbabilityTheory

namespace Funktor.ScottishBook191

open _root_.ScottishBook191

variable {X : Type*}

variable [MeasurableSpace X]

variable {μ : Measure X}

/-- **L2.** Finite intersections of sets of an independent class `B` outside `B₀ ⊆ B` are
independent of `σ(B₀)`. -/
theorem measure_inter_eq_mul_of_generateFrom [IsProbabilityMeasure μ] {B : Set (Set X)}
    (hB : IsIndependentClass μ B) {B₀ : Set (Set X)} (hB₀ : B₀ ⊆ B) {s : Finset (Set X)}
    (hs : ↑s ⊆ B) (hdisj : ∀ A ∈ s, A ∉ B₀) {C : Set X} (hC : MeasurableSet[generateFrom B₀] C) :
    μ ((⋂ A ∈ s, A) ∩ C) = μ (⋂ A ∈ s, A) * μ C := by
  classical
  set S := ⋂ A ∈ s, A
  have hBm : ∀ A ∈ B, MeasurableSet A := hB.1
  have hle : generateFrom B₀ ≤ ‹MeasurableSpace X› := generateFrom_le fun A hA ↦ hBm A (hB₀ hA)
  have hSm : MeasurableSet S := Finset.measurableSet_biInter s fun A hA ↦ hBm A (hs hA)
  have key : ∀ u v : Finset (Set X), ⋂ A ∈ u ∪ v, A = (⋂ A ∈ u, A) ∩ ⋂ A ∈ v, A := by
    intro u v; ext x; simp [or_imp, forall_and]
  set p : Set (Set X) := {t | ∃ u : Finset (Set X), ↑u ⊆ B₀ ∧ t = ⋂ A ∈ u, A}
  have hp : IsPiSystem p := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ -
    refine ⟨u ∪ u', ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset hu hu'
    · rw [key]
  have hgen : generateFrom B₀ = generateFrom p := by
    refine le_antisymm (generateFrom_mono fun A hA ↦ ⟨{A}, by simpa using hA, by simp⟩) ?_
    refine generateFrom_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.measurableSet_biInter u fun A hA ↦ measurableSet_generateFrom (hu hA)
  refine induction_on_inter (m := generateFrom B₀) (C := fun t _ ↦ μ (S ∩ t) = μ S * μ t)
    hgen hp ?_ ?_ ?_ ?_ C hC
  · simp
  · rintro _ ⟨u, hu, rfl⟩
    have hsu : Disjoint s u := Finset.disjoint_left.2 fun A hA hAu ↦ hdisj A hA (hu hAu)
    have hsu' : (↑(s ∪ u) : Set (Set X)) ⊆ B := by
      rw [Finset.coe_union]; exact Set.union_subset hs (hu.trans hB₀)
    simp only [S]
    rw [← key, hB.2 _ hsu', Finset.prod_union hsu, hB.2 s hs,
      hB.2 u (hu.trans hB₀)]
  · intro t htm ih
    have htm' : MeasurableSet t := hle _ htm
    have h1 : μ (S ∩ t) + μ (S \ t) = μ S := measure_inter_add_sdiff S htm'
    have h2 : μ (S \ t) = μ S - μ (S ∩ t) := by
      rw [← h1, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    rw [← Set.sdiff_eq, h2, ih, prob_compl_eq_one_sub htm',
      ENNReal.mul_sub fun _ _ ↦ measure_ne_top _ _, mul_one]
  · intro f hdisj' hfm ih
    rw [Set.inter_iUnion, measure_iUnion, measure_iUnion hdisj' fun i ↦ hle _ (hfm i),
      ← ENNReal.tsum_mul_left]
    · exact tsum_congr ih
    · exact fun i j hij ↦ (hdisj' hij).mono Set.inter_subset_right Set.inter_subset_right
    · exact fun i ↦ hSm.inter (hle _ (hfm i))

/-- **L3.** Sets of measure `0` or `1` in `B` can be dropped: every set of `σ(B)` is a.e. equal to a
set of `σ(B₁)`, `B₁ = {A ∈ B | 0 < μ A < 1}`. -/
theorem exists_ae_eq_generateFrom_nontrivial [IsProbabilityMeasure μ] {B : Set (Set X)}
    (hB : ∀ A ∈ B, MeasurableSet A) {C : Set X} (hC : MeasurableSet[generateFrom B] C) :
    ∃ C', MeasurableSet[generateFrom {A ∈ B | 0 < μ A ∧ μ A < 1}] C' ∧
      μ (symmDiff C C') = 0 := by
  refine generateFrom_induction (C := B) (p := fun s _ ↦ ∃ C',
    MeasurableSet[generateFrom {A ∈ B | 0 < μ A ∧ μ A < 1}] C' ∧ μ (symmDiff s C') = 0)
    ?_ ?_ ?_ ?_ C hC
  · intro A hA _
    by_cases h0 : μ A = 0
    · exact ⟨∅, @MeasurableSet.empty _ (generateFrom _), by simpa using h0⟩
    by_cases h1 : μ A = 1
    · refine ⟨Set.univ, @MeasurableSet.univ _ (generateFrom _), ?_⟩
      rw [show symmDiff A Set.univ = Aᶜ by simp [symmDiff, Set.compl_eq_univ_sdiff]]
      exact (prob_compl_eq_zero_iff (hB A hA)).2 h1
    · exact ⟨A, measurableSet_generateFrom ⟨hA, pos_iff_ne_zero.2 h0,
        lt_of_le_of_ne prob_le_one h1⟩, by simp⟩
  · exact ⟨∅, @MeasurableSet.empty _ (generateFrom _), by simp⟩
  · rintro t - ⟨C', hC', h⟩
    exact ⟨C'ᶜ, hC'.compl, by rwa [compl_symmDiff_compl]⟩
  · rintro f - ih
    choose C' hC' h using ih
    refine ⟨⋃ n, C' n, MeasurableSet.iUnion hC', ?_⟩
    refine measure_mono_null ?_ (measure_iUnion_null h)
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
    rcases hx with ⟨⟨n, hn⟩, hx⟩ | ⟨⟨n, hn⟩, hx⟩
    · exact ⟨n, Or.inl ⟨hn, hx n⟩⟩
    · exact ⟨n, Or.inr ⟨hn, hx n⟩⟩

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The product of fair coins indexed by `I`. -/
noncomputable def P (I : Type*) : Measure (I → Bool) := Measure.infinitePi fun _ : I ↦ coin

instance (I : Type*) : IsProbabilityMeasure (P I) := by unfold P; infer_instance

/-- The `t`-th coordinate is `true`. -/
def H {I : Type*} (t : I) : Set (I → Bool) := {x | x t = true}

lemma measurableSet_H {I : Type*} (t : I) : MeasurableSet (H t) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply t)

lemma P_two {I : Type*} {t s : I} (hts : t ≠ s) (b c : Bool) :
    P I {x | x t = b ∧ x s = c} = 4⁻¹ := by
  classical
  have : {x : I → Bool | x t = b ∧ x s = c} =
      (↑({t, s} : Finset I) : Set I).pi fun i ↦ if i = t then {b} else {c} := by
    ext x
    simp [hts, eq_comm]
  rw [this, P, Measure.infinitePi_pi _ fun i _ ↦ by split_ifs <;> exact measurableSet_singleton _,
    Finset.prod_pair hts]
  simp only [if_neg hts.symm, coin_singleton, ite_true]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

lemma P_H {I : Type*} (t : I) : P I (H t) = 2⁻¹ := by
  classical
  have : H t = (↑({t} : Finset I) : Set I).pi fun _ ↦ {true} := by
    ext x; simp [H]
  rw [this, P, Measure.infinitePi_pi _ fun i _ ↦ measurableSet_singleton _, Finset.prod_singleton,
    coin_singleton]

/-- **L5.** Distinct coordinate sets are `½` apart under the coin product. -/
lemma P_symmDiff_H {I : Type*} {t s : I} (hts : t ≠ s) :
    P I (symmDiff (H t) (H s)) = 2⁻¹ := by
  have h : symmDiff (H t) (H s) =
      {x | x t = true ∧ x s = false} ∪ {x | x t = false ∧ x s = true} := by
    ext x
    simp only [H, Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_union]
    cases x t <;> cases x s <;> simp
  rw [h, measure_union, P_two hts, P_two hts]
  · have h4 : (4 : ENNReal)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  · exact Set.disjoint_left.2 fun x h1 h2 ↦ by simp_all
  · exact ((measurableSet_singleton false).preimage (measurable_pi_apply t)).inter
      ((measurableSet_singleton true).preimage (measurable_pi_apply s))

/-- **L6.** The coin product over an infinite index set is convex: a set of positive measure is
split by some coordinate into two parts of positive measure. -/
lemma exists_split {I : Type*} [Infinite I] {A : Set (I → Bool)} (hA : MeasurableSet A)
    (hpos : 0 < P I A) : ∃ t, 0 < P I (A ∩ H t) ∧ P I (A ∩ H t) < P I A := by
  classical
  set a := (P I).real A with ha_def
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  obtain ⟨K, hK, hKA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P I)
    isSetRing_measurableCylinders
    ⟨{Set.univ}, Set.countable_singleton _,
      by simpa using univ_mem_measurableCylinders (fun _ : I ↦ Bool),
      by simp⟩
    generateFrom_measurableCylinders.symm hA (ε := ENNReal.ofReal (a / 4)) (by simpa using ha)
  rw [mem_measurableCylinders] at hK
  obtain ⟨F, S, hS, rfl⟩ := hK
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset F
  have hind : iIndepFun (fun i (ω : I → Bool) ↦ ω i) (P I) :=
    iIndepFun_infinitePi (P := fun _ ↦ coin) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have h2 := hind.indepFun_finset F {t} (Finset.disjoint_singleton_right.2 ht)
    fun i ↦ measurable_pi_apply i
  have h3 := h2.measure_inter_preimage_eq_mul S
    {y : ({t} : Finset I) → Bool | y ⟨t, Finset.mem_singleton_self t⟩ = true} hS
    ((measurableSet_singleton true).preimage (measurable_pi_apply _))
  change P I (cylinder (α := fun _ : I ↦ Bool) F S ∩ H t) =
    P I (cylinder (α := fun _ : I ↦ Bool) F S) * P I (H t) at h3
  rw [P_H] at h3
  set K := cylinder (α := fun _ : I ↦ Bool) F S
  have hKm : MeasurableSet K := hS.cylinder F
  have hHt := measurableSet_H (I := I) t
  set k := (P I).real K
  set x := (P I).real (A ∩ H t)
  have hy : (P I).real (K ∩ H t) = k / 2 := by
    simp only [measureReal_def, h3, k, ENNReal.toReal_mul, ENNReal.toReal_inv]
    norm_num; ring
  have hsd : (P I).real (symmDiff A K) < a / 4 := by
    rw [symmDiff_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hKA
  have h1 : |a - k| ≤ (P I).real (symmDiff A K) :=
    abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hKm.nullMeasurableSet
  have h4 : |x - k / 2| ≤ (P I).real (symmDiff A K) := by
    rw [← hy]
    refine (abs_measureReal_sub_le_measureReal_symmDiff (hA.inter hHt).nullMeasurableSet
      (hKm.inter hHt).nullMeasurableSet).trans (measureReal_mono ?_)
    rw [← Set.inter_symmDiff_distrib_right]
    exact Set.inter_subset_left
  have hx0 : 0 < x := by
    have := (abs_le.1 h1).2; have := (abs_le.1 h4).1; linarith
  have hxa : x < a := by
    have := (abs_le.1 h1).1; have := (abs_le.1 h4).2; linarith
  refine ⟨t, ENNReal.toReal_pos_iff.1 hx0 |>.1, ?_⟩
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hxa

/- The example. -/

/-- The underlying space: coins on `ℕ` and coins on `ℝ`, side by side. -/
abbrev Sp := (ℕ → Bool) ⊕ (ℝ → Bool)

/-- Half the coins on `ℕ` plus half the coins on `ℝ`. -/
noncomputable def μ0 : Measure Sp := (2⁻¹ : ENNReal) • ((P ℕ).map Sum.inl + (P ℝ).map Sum.inr)

lemma μ0_apply {A : Set Sp} (hA : MeasurableSet A) :
    μ0 A = 2⁻¹ * (P ℕ (Sum.inl ⁻¹' A) + P ℝ (Sum.inr ⁻¹' A)) := by
  simp [μ0, Measure.map_apply measurable_inl hA, Measure.map_apply measurable_inr hA, mul_add]

instance : IsProbabilityMeasure μ0 := ⟨by
  rw [μ0_apply MeasurableSet.univ]
  simp [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

lemma μ0_inl_part {A : Set Sp} (hA : MeasurableSet A) :
    μ0 (A ∩ Set.range Sum.inl) = 2⁻¹ * P ℕ (Sum.inl ⁻¹' A) := by
  rw [μ0_apply (hA.inter measurableSet_range_inl), Set.preimage_inter, Set.preimage_inter,
    Set.preimage_inr_range_inl, Set.inter_empty, measure_empty, add_zero]
  simp

lemma μ0_inr_image {E : Set (ℝ → Bool)} (hE : MeasurableSet E) :
    μ0 (Sum.inr '' E) = 2⁻¹ * P ℝ E := by
  rw [μ0_apply (measurableSet_inr_image.2 hE), Set.preimage_inl_image_inr, measure_empty, zero_add,
    Set.preimage_image_eq _ Sum.inr_injective]

/-- **L7.** `μ0` is convex. -/
lemma isConvex_μ0 : IsConvex μ0 := by
  intro A hA hpos
  rw [μ0_apply hA] at hpos
  by_cases h1 : 0 < P ℕ (Sum.inl ⁻¹' A)
  · obtain ⟨t, ht1, ht2⟩ := exists_split (hA.preimage measurable_inl) h1
    have hm : MeasurableSet (A ∩ Sum.inl '' H t) :=
      hA.inter (measurableSet_inl_image.2 (measurableSet_H t))
    have hval : μ0 (A ∩ Sum.inl '' H t) = 2⁻¹ * P ℕ (Sum.inl ⁻¹' A ∩ H t) := by
      rw [μ0_apply hm, Set.preimage_inter, Set.preimage_inter, Set.preimage_inr_image_inl,
        Set.inter_empty, measure_empty, add_zero, Set.preimage_image_eq _ Sum.inl_injective]
    refine ⟨A ∩ Sum.inl '' H t, Set.inter_subset_left, hm, ?_, ?_⟩
    · rw [hval]; exact ENNReal.mul_pos (by simp) ht1.ne'
    · rw [hval, μ0_apply hA, mul_comm, mul_comm (2⁻¹ : ENNReal)]
      exact ENNReal.mul_lt_mul_left (by simp) (by simp) (ht2.trans_le le_self_add)
  · have h2 : 0 < P ℝ (Sum.inr ⁻¹' A) := by
      rw [not_lt, nonpos_iff_eq_zero] at h1
      rw [h1, zero_add] at hpos
      exact pos_of_ne_zero fun h ↦ by simp [h] at hpos
    obtain ⟨t, ht1, ht2⟩ := exists_split (hA.preimage measurable_inr) h2
    have hm : MeasurableSet (A ∩ Sum.inr '' H t) :=
      hA.inter (measurableSet_inr_image.2 (measurableSet_H t))
    have hval : μ0 (A ∩ Sum.inr '' H t) = 2⁻¹ * P ℝ (Sum.inr ⁻¹' A ∩ H t) := by
      rw [μ0_apply hm, Set.preimage_inter, Set.preimage_inter, Set.preimage_inl_image_inr,
        Set.inter_empty, measure_empty, zero_add, Set.preimage_image_eq _ Sum.inr_injective]
    refine ⟨A ∩ Sum.inr '' H t, Set.inter_subset_left, hm, ?_, ?_⟩
    · rw [hval]; exact ENNReal.mul_pos (by simp) ht1.ne'
    · rw [hval, μ0_apply hA, mul_comm, mul_comm (2⁻¹ : ENNReal)]
      exact ENNReal.mul_lt_mul_left (by simp) (by simp) (ht2.trans_le le_add_self)

/-- **Main step.** `μ0` has no base. -/
theorem not_isBase_μ0 (B : Set (Set Sp)) : ¬ IsBase μ0 B := by
  intro hB
  classical
  have hBm : ∀ A ∈ B, MeasurableSet A := hB.1.1
  -- Step 1: the part `Y = range inr` lies in `σ(B₀)` up to a null set, `B₀ ⊆ B` countable.
  obtain ⟨C, hCσ, hYC⟩ := hB.2 _ (measurableSet_range_inr (α := ℕ → Bool) (β := ℝ → Bool))
  obtain ⟨B₀, hB₀B, hB₀c, hC₀⟩ := exists_countable_subset_measurableSet_generateFrom hCσ
  have hCZ : Cᶜ =ᵐ[μ0] Set.range Sum.inl := by
    rw [← Set.compl_range_inr]
    exact (measure_symmDiff_eq_zero_iff.1 hYC).symm.compl
  have hμZ : μ0 (Set.range Sum.inl) = 2⁻¹ := by
    have := μ0_inl_part (A := Set.univ) MeasurableSet.univ
    rwa [Set.univ_inter, Set.preimage_univ, measure_univ, mul_one] at this
  have hμC : μ0 Cᶜ = 2⁻¹ := (measure_congr hCZ).trans hμZ
  -- Step 2: on the part `Z = range inl`, sets of `B` outside `B₀` keep their joint measures.
  have hpart : ∀ s : Finset (Set Sp), ↑s ⊆ B → (∀ A ∈ s, A ∉ B₀) →
      P ℕ (Sum.inl ⁻¹' ⋂ A ∈ s, A) = μ0 (⋂ A ∈ s, A) := by
    intro s hs hs0
    have h := measure_inter_eq_mul_of_generateFrom hB.1 hB₀B hs hs0 hC₀.compl
    have hSm : MeasurableSet (⋂ A ∈ s, A) :=
      Finset.measurableSet_biInter s fun A hA ↦ hBm A (hs hA)
    have e : μ0 ((⋂ A ∈ s, A) ∩ Cᶜ) = μ0 ((⋂ A ∈ s, A) ∩ Set.range Sum.inl) :=
      measure_congr ((Filter.EventuallyEq.refl _ _).inter hCZ)
    rw [e, μ0_inl_part hSm, hμC, mul_comm (μ0 _)] at h
    exact (ENNReal.mul_right_inj (by simp) (by simp)).1 h
  -- Step 3: for each `δ`, the sets of `B \ B₀` with measure in `[δ, 1 - δ]` are countably many.
  set δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  set F : ℕ → Set (Set Sp) := fun n ↦
    {A | A ∈ B ∧ A ∉ B₀ ∧ δ n ≤ μ0.real A ∧ μ0.real A ≤ 1 - δ n}
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense (P ℕ)
  have hF : ∀ n, (F n).Countable := by
    intro n
    rw [← Set.countable_coe_iff]
    refine countable_of_separated (P ℕ) (fun A : F n ↦ Sum.inl ⁻¹' (A : Set Sp)) h𝒜c ?_
      (ε := 2 * δ n ^ 2) (by have := hδ n; positivity) ?_
    · intro A δ' hδ'
      exact h𝒜.approx _ ((hBm _ A.2.1).preimage measurable_inl) (measure_ne_top _ _) δ' hδ'
    · rintro ⟨A, hA, hA0, hA1, hA2⟩ ⟨A', hA', hA0', hA1', hA2'⟩ hne
      have hne' : A ≠ A' := fun h ↦ hne (Subtype.ext h)
      have e1 : P ℕ (Sum.inl ⁻¹' A) = μ0 A := by
        simpa using hpart {A} (by simpa using hA) (by simpa using hA0)
      have e2 : P ℕ (Sum.inl ⁻¹' A') = μ0 A' := by
        simpa using hpart {A'} (by simpa using hA') (by simpa using hA0')
      have hI : ⋂ x ∈ ({A, A'} : Finset (Set Sp)), x = A ∩ A' := by ext; simp
      have hs2 : (↑({A, A'} : Finset (Set Sp)) : Set (Set Sp)) ⊆ B := by
        simp [Set.insert_subset_iff, hA, hA']
      have e12 : P ℕ (Sum.inl ⁻¹' A ∩ Sum.inl ⁻¹' A') = μ0 A * μ0 A' := by
        have h1 := hpart {A, A'} hs2 (by simp [hA0, hA0'])
        have h2 := hB.1.2 {A, A'} hs2
        rw [Finset.prod_pair hne', hI] at h2
        rw [hI, Set.preimage_inter] at h1
        rw [h1, h2]
      have hSm : MeasurableSet (Sum.inl ⁻¹' A : Set (ℕ → Bool)) :=
        (hBm A hA).preimage measurable_inl
      have hTm : MeasurableSet (Sum.inl ⁻¹' A' : Set (ℕ → Bool)) :=
        (hBm A' hA').preimage measurable_inl
      rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      change 2 * δ n ^ 2 ≤ (P ℕ).real (symmDiff (Sum.inl ⁻¹' A) (Sum.inl ⁻¹' A'))
      rw [measureReal_symmDiff_eq hSm hTm]
      have d1 := measureReal_inter_add_sdiff (μ := P ℕ) (s := Sum.inl ⁻¹' A) hTm
      have d2 := measureReal_inter_add_sdiff (μ := P ℕ) (s := Sum.inl ⁻¹' A') hSm
      rw [Set.inter_comm] at d2
      have r1 : (P ℕ).real (Sum.inl ⁻¹' A) = μ0.real A := by simp [measureReal_def, e1]
      have r2 : (P ℕ).real (Sum.inl ⁻¹' A') = μ0.real A' := by simp [measureReal_def, e2]
      have r12 : (P ℕ).real (Sum.inl ⁻¹' A ∩ Sum.inl ⁻¹' A') = μ0.real A * μ0.real A' := by
        simp [measureReal_def, e12, ENNReal.toReal_mul]
      have hδn := hδ n
      have m1 : δ n * δ n ≤ μ0.real A * (1 - μ0.real A') :=
        mul_le_mul hA1 (by linarith) hδn.le (by linarith)
      have m2 : δ n * δ n ≤ μ0.real A' * (1 - μ0.real A) :=
        mul_le_mul hA1' (by linarith) hδn.le (by linarith)
      nlinarith
  -- Step 4: hence only countably many sets of `B` are nontrivial.
  set B₁ : Set (Set Sp) := {A ∈ B | 0 < μ0 A ∧ μ0 A < 1} with hB₁def
  have hB₁ : B₁.Countable := by
    refine (hB₀c.union (Set.countable_iUnion hF)).mono ?_
    rintro A ⟨hA, hpos, hlt⟩
    by_cases hA0 : A ∈ B₀
    · exact Or.inl hA0
    right
    have ha0 : 0 < μ0.real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have ha1 : μ0.real A < 1 := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt
      simpa [measureReal_def] using this
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ha0 (sub_pos.2 ha1))
    refine Set.mem_iUnion.2 ⟨n, hA, hA0, (hn.trans_le (min_le_left _ _)).le, ?_⟩
    have := hn.trans_le (min_le_right _ _)
    linarith
  -- Step 5: the coordinate sets on `Y` are a.e. in `σ(B₁)` and pairwise `¼` apart.
  have hD : ∀ t : ℝ, ∃ D, MeasurableSet[generateFrom B₁] D ∧
      (Sum.inr '' H t : Set Sp) =ᵐ[μ0] D := by
    intro t
    obtain ⟨C', hC'σ, hC'⟩ := hB.2 _ (measurableSet_inr_image.2 (measurableSet_H t))
    obtain ⟨D, hDσ, hD⟩ := exists_ae_eq_generateFrom_nontrivial (μ := μ0) hBm hC'σ
    exact ⟨D, hDσ, (measure_symmDiff_eq_zero_iff.1 hC').trans (measure_symmDiff_eq_zero_iff.1 hD)⟩
  choose D hDσ hDE using hD
  have hsepD : ∀ t s : ℝ, t ≠ s → μ0 (symmDiff (D t) (D s)) = 4⁻¹ := by
    intro t s hts
    rw [← measure_congr ((hDE t).symmDiff (hDE s)), ← Set.image_symmDiff Sum.inr_injective,
      μ0_inr_image ((measurableSet_H t).symmDiff (measurableSet_H s)), P_symmDiff_H hts,
      ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  -- Step 6: `σ(B₁)` is countably generated, so `ℝ` would be countable.
  have hle : generateFrom (generateSetAlgebra B₁) ≤ (inferInstance : MeasurableSpace Sp) := by
    rw [generateFrom_generateSetAlgebra_eq]
    exact generateFrom_le fun A hA ↦ hBm A hA.1
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
    (m := generateFrom (generateSetAlgebra B₁)) (μ0.trim hle) isSetAlgebra_generateSetAlgebra rfl
  have : Countable ℝ := by
    refine countable_of_separated μ0 D (countable_generateSetAlgebra hB₁) ?_ (ε := 1 / 4)
      (by norm_num) ?_
    · intro t δ' hδ'
      have hDt : MeasurableSet[generateFrom (generateSetAlgebra B₁)] (D t) := by
        rw [generateFrom_generateSetAlgebra_eq]; exact hDσ t
      have hfin : μ0.trim hle (D t) ≠ ⊤ := by
        rw [trim_measurableSet_eq hle hDt]; exact measure_ne_top _ _
      obtain ⟨u, hu, hlt⟩ := @Measure.MeasureDense.approx Sp (generateFrom (generateSetAlgebra B₁))
        _ _ hdense (D t) hDt hfin δ' hδ'
      have hum := @Measure.MeasureDense.measurable Sp (generateFrom (generateSetAlgebra B₁))
        _ _ hdense u hu
      refine ⟨u, hu, ?_⟩
      rwa [trim_measurableSet_eq hle (hDt.symmDiff hum)] at hlt
    · intro t s hts
      rw [hsepD t s hts, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  exact not_countable this

/-- **Problem 191** (negative answer): a convex probability measure need not have a base. -/
theorem scottish_book_191 :
    ¬ ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
      IsConvex μ → ∃ B, IsBase μ B := by
  intro h
  obtain ⟨B, hB⟩ := h Sp μ0 isConvex_μ0
  exact not_isBase_μ0 B hB

end Funktor.ScottishBook191
