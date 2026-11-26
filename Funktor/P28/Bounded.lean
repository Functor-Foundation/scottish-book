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
import Funktor.P28.Dense
import Funktor.P28.SmallTerms
import Funktor.P28.Dwell

/-!
# Bounded terms (fact (2) of Scottish Book Problem 28)

If the terms of `∑ a n` are bounded and some rearrangement is `C₁`-summable, then the set `R` of
`C₁`-sums of rearrangements is a single point (and then the series converges absolutely) or all of
`ℝ` (`rearrSums_bounded`). The problem states this as known; the zbMATH review of Bagemihl and
Erdős (Acta Math. 92 (1954)) attributes it to Mazur (1929, not seen).

Our proof follows the case division of `Funktor.P28.Synthesis`: after removing the small terms
and moving a `C₁`-sum to `0`, the remaining terms `a₂` are bounded and bounded away from `0` when
nonzero. If they are finitely many, the series converges absolutely. Otherwise there are infinitely
many positive and negative terms (a `C₁`-summable series of terms of one sign converges), and some
`C₁`-convergent rearrangement has no long gaps of zeros: the given one if there are finitely many
zeros, the arrangement of `Funktor.P28.Dwell` otherwise. Then `R = ℝ` by `denseTermsClaim`.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- The series `0 + 0 + ⋯` has only the `C₁`-sum `0`. -/
theorem rearrSums_zero : rearrSums (0 : ℕ → ℝ) = {0} := by
  have h0 : ∀ π : Equiv.Perm ℕ, cesaroMean ((0 : ℕ → ℝ) ∘ π) = fun _ ↦ 0 := fun π ↦
    funext fun N ↦ by simp [cesaroMean]
  ext σ
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨π, hπ⟩
    rw [h0] at hπ
    exact tendsto_nhds_unique hπ tendsto_const_nhds
  · rintro rfl
    exact ⟨1, by rw [h0]; exact tendsto_const_nhds⟩

/-- A convergent real series has only its sum as a `C₁`-sum of a rearrangement. -/
theorem rearrSums_of_summable {a : ℕ → ℝ} (hs : Summable a) : rearrSums a = {∑' n, a n} := by
  have h := rearrSums_add_of_summable (a := 0) hs
  rw [zero_add, rearrSums_zero, Set.image_singleton, zero_add] at h
  exact h

/-- If some rearrangement is `C₁`-summable and the nonzero terms are bounded away from `0` and
infinitely many, infinitely many of them are positive. -/
theorem infinite_pos {a : ℕ → ℝ} (hne : (rearrSums a).Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ n, a n ≠ 0 → δ ≤ |a n|) (hinf : {i | a i ≠ 0}.Infinite) :
    {i | 0 < a i}.Infinite := by
  intro hfin
  set c : ℕ → ℝ := fun i ↦ if 0 < a i then a i else 0 with hc
  have hcs : Summable c := by
    refine summable_of_hasFiniteSupport (hfin.subset fun i hi ↦ ?_)
    simp only [Function.mem_support, hc] at hi
    by_contra h
    exact hi (if_neg h)
  obtain ⟨σ, hσ⟩ := hne
  have hR := rearrSums_add_of_summable (a := a - c) hcs
  rw [sub_add_cancel] at hR
  rw [hR] at hσ
  obtain ⟨τ, ⟨π, hπ⟩, -⟩ := hσ
  -- `-(a - c) ∘ π` has nonnegative terms
  have hnn : ∀ n, 0 ≤ (-((a - c) ∘ π)) n := by
    intro n
    simp only [Pi.neg_apply, Function.comp_apply, Pi.sub_apply, hc]
    split_ifs with h
    · simp
    · linarith [not_lt.1 h]
  have hπ' : Tendsto (cesaroMean (-((a - c) ∘ π))) atTop (𝓝 (-τ)) := by
    have : cesaroMean (-((a - c) ∘ π)) = fun N ↦ -cesaroMean ((a - c) ∘ π) N :=
      funext fun N ↦ cesaroMean_neg _ N
    rw [this]
    exact hπ.neg
  have hs := summable_of_nonneg_of_tendsto_cesaroMean hnn hπ'
  have hs1 : Summable (a - c) := by
    have h' : Summable ((a - c) ∘ π) := (summable_neg_iff (f := (a - c) ∘ π)).1 hs
    exact (Equiv.summable_iff π).1 h'
  have hs2 : Summable a := by simpa using hs1.add hcs
  have hfin2 : {i | ¬ |a i| < δ}.Finite := by
    have := hs2.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)
    simpa [Real.dist_eq] using this
  exact hinf (hfin2.subset fun i hi ↦ not_lt.2 (hlow i hi))

/-- The same for negative terms. -/
theorem infinite_neg {a : ℕ → ℝ} (hne : (rearrSums a).Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ n, a n ≠ 0 → δ ≤ |a n|) (hinf : {i | a i ≠ 0}.Infinite) :
    {i | a i < 0}.Infinite := by
  have hne' : (rearrSums (-a)).Nonempty := by
    obtain ⟨σ, hσ⟩ := hne
    exact ⟨-σ, mem_rearrSums_neg.2 (by rwa [neg_neg])⟩
  have h := infinite_pos hne' hδ (fun n hn ↦ by
    simpa using hlow n (by simpa using hn)) (by simpa using hinf)
  simpa using h

/-- **The core of the bounded case.** Terms bounded and bounded away from `0` when nonzero,
`0` a `C₁`-sum of a rearrangement and `R ≠ ℝ`: only finitely many terms are nonzero. -/
theorem finite_nonzero_of_bounded {a : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ) (hb : ∀ n, |a n| ≤ C)
    (hlow : ∀ n, a n ≠ 0 → δ ≤ |a n|) (h0 : (0 : ℝ) ∈ rearrSums a)
    (hu : rearrSums a ≠ Set.univ) : {i | a i ≠ 0}.Finite := by
  by_contra hinf
  by_cases hZ : {i | a i = 0}.Infinite
  · obtain ⟨π, hπ, hng⟩ := exists_perm_not_hasGaps_of_bounded hδ hb hlow
      (infinite_pos ⟨0, h0⟩ hδ hlow hinf) (infinite_neg ⟨0, h0⟩ hδ hlow hinf) hZ
    exact hu (denseTermsClaim a ⟨δ, hδ, hlow⟩ π 0 hπ hng)
  · obtain ⟨π, hπ⟩ := h0
    have hng : ¬ HasGaps (a ∘ π) := fun hg ↦ hZ (infinite_zero_of_comp hg.infinite_zero)
    exact hu (denseTermsClaim a ⟨δ, hδ, hlow⟩ π 0 hπ hng)

/-- **Fact (2) of Scottish Book Problem 28.** For bounded terms, a nonempty set of
`C₁`-sums of rearrangements is a single point, and then the series converges absolutely, or all
of `ℝ`. -/
theorem rearrSums_bounded {a : ℕ → ℝ} (ha : ∃ C, ∀ n, |a n| ≤ C) (hne : (rearrSums a).Nonempty) :
    (∃ σ, rearrSums a = {σ} ∧ Summable fun n ↦ |a n|) ∨ rearrSums a = Set.univ := by
  by_cases hu : rearrSums a = Set.univ
  · exact Or.inr hu
  left
  obtain ⟨C, hC⟩ := ha
  -- remove the small terms
  by_cases hsmall : ∃ ε > 0, Summable fun n ↦ if |a n| < ε then a n else 0
  swap
  · push Not at hsmall
    exact absurd (smallTermsClaim a hne hsmall) hu
  obtain ⟨ε, hε, hb⟩ := hsmall
  set b : ℕ → ℝ := fun n ↦ if |a n| < ε then a n else 0 with hbdef
  set a₁ : ℕ → ℝ := a - b with ha₁
  have hab : a = a₁ + b := by rw [ha₁, sub_add_cancel]
  have hR : rearrSums a = (fun σ ↦ σ + ∑' n, b n) '' rearrSums a₁ := by
    rw [← rearrSums_add_of_summable hb, ← hab]
  have ha₁big : ∀ n, a₁ n ≠ 0 → ε ≤ |a n| ∧ a₁ n = a n := by
    intro n hn
    simp only [ha₁, hbdef, Pi.sub_apply] at hn ⊢
    by_cases h : |a n| < ε
    · rw [if_pos h, sub_self] at hn; exact absurd rfl hn
    · rw [if_neg h, sub_zero]; exact ⟨not_lt.1 h, rfl⟩
  have ha₁C : ∀ n, |a₁ n| ≤ C := by
    intro n
    by_cases hn : a₁ n = 0
    · rw [hn, abs_zero]; exact (abs_nonneg _).trans (hC 0)
    · rw [(ha₁big n hn).2]; exact hC n
  -- move a `C₁`-sum to `0` by changing the first term
  obtain ⟨σ, hσ⟩ := hne
  rw [hR] at hσ
  obtain ⟨σ₁, hσ₁, -⟩ := hσ
  set e : ℕ → ℝ := fun n ↦ if n = 0 then σ₁ else 0 with he
  have hes : HasSum e σ₁ := hasSum_ite_eq 0 σ₁
  set a₂ : ℕ → ℝ := a₁ - e with ha₂
  have ha₁₂ : a₁ = a₂ + e := by rw [ha₂, sub_add_cancel]
  have hR₁ : rearrSums a₁ = (fun σ ↦ σ + σ₁) '' rearrSums a₂ := by
    rw [ha₁₂, rearrSums_add_of_summable hes.summable, hes.tsum_eq]
  have h0 : (0 : ℝ) ∈ rearrSums a₂ := by
    rw [hR₁] at hσ₁
    obtain ⟨τ, hτ, hτσ⟩ := hσ₁
    have : τ = 0 := by linarith
    rwa [this] at hτ
  have ha₂n : ∀ n, 0 < n → a₂ n = a₁ n := fun n hn ↦ by
    simp only [ha₂, he, Pi.sub_apply, if_neg hn.ne', sub_zero]
  -- the terms of `a₂` are bounded, and bounded away from `0`
  have hb₂ : ∀ n, |a₂ n| ≤ C + |σ₁| := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have he0 : e 0 = σ₁ := by simp [he]
      rw [show a₂ 0 = a₁ 0 - e 0 from rfl, he0]
      exact (abs_sub _ _).trans (by linarith [ha₁C 0])
    · rw [ha₂n n hn]; linarith [ha₁C n, abs_nonneg σ₁]
  have hδ : ∃ δ > 0, ∀ n, a₂ n ≠ 0 → δ ≤ |a₂ n| := by
    by_cases h0' : a₂ 0 = 0
    · refine ⟨ε, hε, fun n hn ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact absurd h0' hn
      · rw [ha₂n n hn0] at hn ⊢
        obtain ⟨h1, h2⟩ := ha₁big n hn
        rwa [h2]
    · refine ⟨min ε |a₂ 0|, lt_min hε (abs_pos.2 h0'), fun n hn ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact min_le_right _ _
      · rw [ha₂n n hn0] at hn ⊢
        obtain ⟨h1, h2⟩ := ha₁big n hn
        rw [h2]
        exact (min_le_left _ _).trans h1
  have huniv : rearrSums a₂ ≠ Set.univ := by
    intro h
    apply hu
    rw [hR, hR₁, h, image_add_univ, image_add_univ]
  obtain ⟨δ, hδ0, hlow⟩ := hδ
  -- finitely many nonzero terms: the series converges absolutely
  have hfin := finite_nonzero_of_bounded hδ0 hb₂ hlow h0 huniv
  have hs₂ : Summable a₂ := summable_of_hasFiniteSupport (hfin.subset fun i hi ↦ hi)
  have hsa : Summable a := by
    rw [hab, ha₁₂]
    exact (hs₂.add hes.summable).add hb
  exact ⟨∑' n, a n, rearrSums_of_summable hsa, summable_abs_iff.2 hsa⟩

end Funktor.P28
