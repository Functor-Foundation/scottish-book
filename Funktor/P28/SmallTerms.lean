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
import Funktor.P28.Greedy
import Funktor.P28.Small
import Funktor.P28.Synthesis

/-!
# The case of small terms (§2 of Bagemihl–Erdős)

If some rearrangement of `∑ a n` is `C₁`-convergent and, for every `ε > 0`, the terms of absolute
value less than `ε` are not summable (the sum of their absolute values diverges), then every real
number is the `C₁`-sum of a rearrangement (`smallTermsClaim`).

Our proof reduces this to the greedy construction `mem_rearrSums_of_initAcc`:
1. after changing the sign of `a` if necessary, the positive terms below any `ε` diverge;
2. a sparse subsequence of positive terms with `a (φ k) < 2⁻ᵏ` is absolutely convergent; removing
   it (which translates `R`) produces infinitely many zero terms and keeps the divergence of the
   small positive terms;
3. the negative terms diverge, otherwise the series would be convergent, since a `C₁`-summable
   series of nonnegative terms converges;
4. hence every real number is initially accessible: add negative terms until the sum drops below the
   target, then small positive terms until it comes back within `ε`.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- The positive terms of `a` smaller than `ε` (the other terms replaced by `0`). -/
noncomputable def posSmall (ε : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 0 < a n ∧ a n < ε then a n else 0

variable {a : ℕ → ℝ} {ε ε' : ℝ}

lemma posSmall_nonneg (n : ℕ) : 0 ≤ posSmall ε a n := by
  unfold posSmall
  split_ifs with h
  · exact h.1.le
  · exact le_rfl

lemma posSmall_mono (h : ε ≤ ε') (n : ℕ) : posSmall ε a n ≤ posSmall ε' a n := by
  unfold posSmall
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans_le h⟩ h2
  · exact h2.1.le
  · exact le_rfl

theorem cesaroMean_neg (a : ℕ → ℝ) (N : ℕ) : cesaroMean (-a) N = -cesaroMean a N := by
  simp only [cesaroMean, Pi.neg_apply, sum_neg_distrib, neg_div]

/-- Changing the sign of the series changes the sign of every `C₁`-sum of a rearrangement. -/
theorem mem_rearrSums_neg {σ : ℝ} : σ ∈ rearrSums (-a) ↔ -σ ∈ rearrSums a := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    have h := hπ.neg
    refine h.congr fun N ↦ ?_
    rw [show (-a) ∘ π = -(a ∘ π) from rfl, cesaroMean_neg, neg_neg]
  · rintro ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    have h := hπ.neg
    rw [neg_neg] at h
    refine h.congr fun N ↦ ?_
    rw [show (-a) ∘ π = -(a ∘ π) from rfl, cesaroMean_neg]

/-- If the negative terms and, for every `ε > 0`, the positive terms below `ε` form divergent
series, then every real number is initially accessible. -/
theorem initAcc_of_not_summable (hneg : ¬ Summable fun n ↦ if a n < 0 then a n else 0)
    (hpos : ∀ ε > 0, ¬ Summable (posSmall ε a)) (β : ℝ) : InitAcc a β := by
  intro ε hε n
  set E := range n with hE
  set s₀ := ∑ i ∈ E, a i with hs₀
  -- negative terms bring the sum below `β`
  have hf0 : ∀ i, 0 ≤ -(if a i < 0 then a i else 0) := fun i ↦ by
    split_ifs with h
    · exact neg_nonneg.2 h.le
    · simp
  have hfns : ¬ Summable fun i ↦ -(if a i < 0 then a i else 0) := fun h ↦
    hneg (by simpa using h.neg)
  obtain ⟨G, hEG, hG⟩ := exists_disjoint_sum_gt_of_not_summable hf0 hfns E (s₀ - β)
  set G₁ := G.filter fun i ↦ a i < 0 with hG₁def
  have hG₁ : ∑ i ∈ G₁, a i = -∑ i ∈ G, -(if a i < 0 then a i else 0) := by
    rw [hG₁def, sum_filter, sum_neg_distrib, neg_neg]
  have hEG₁ : Disjoint E G₁ := disjoint_of_subset_right (filter_subset _ _) hEG
  set s₁ := s₀ + ∑ i ∈ G₁, a i with hs₁def
  have hs₁ : s₁ < β := by linarith
  -- small positive terms bring it back to `[β, β + ε)`
  obtain ⟨H, hH, hHs⟩ := exists_disjoint_sum_gt_of_not_summable (fun i ↦ posSmall_nonneg i)
    (hpos ε hε) (E ∪ G₁) (β - s₁)
  set H₁ := H.filter fun i ↦ 0 < a i ∧ a i < ε with hH₁def
  have hH₁ : ∑ i ∈ H₁, a i = ∑ i ∈ H, posSmall ε a i := by
    rw [hH₁def, sum_filter]
    rfl
  obtain ⟨H', hH'H₁, h1, h2⟩ := Finset.exists_subset_sum_mem_Ico hε (by linarith : 0 ≤ β - s₁) H₁
    (fun i hi ↦ (mem_filter.1 hi).2) (by linarith)
  refine ⟨E ∪ G₁ ∪ H', subset_union_left.trans subset_union_left, ?_⟩
  have hd1 : Disjoint (E ∪ G₁) H' :=
    disjoint_of_subset_right (hH'H₁.trans (filter_subset _ _)) hH
  rw [sum_union hd1, sum_union hEG₁, abs_lt]
  constructor <;> linarith

/-- If some rearrangement is `C₁`-convergent and the small positive terms diverge, the negative
terms diverge. -/
theorem not_summable_negPart (hne : (rearrSums a).Nonempty) (hpos : ¬ Summable (posSmall ε a)) :
    ¬ Summable fun n ↦ if a n < 0 then a n else 0 := by
  intro hs
  set c : ℕ → ℝ := fun n ↦ if a n < 0 then a n else 0 with hc
  set x : ℕ → ℝ := a - c with hx
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ by
    simp only [hx, hc, Pi.sub_apply]
    split_ifs with h
    · simp
    · simpa using not_lt.1 h
  have hR : rearrSums a = (fun σ ↦ σ + ∑' n, c n) '' rearrSums x := by
    rw [← rearrSums_add_of_summable hs, hx, sub_add_cancel]
  rw [hR] at hne
  obtain ⟨-, σ, ⟨π, hπ⟩, -⟩ := hne
  have hxs : Summable x :=
    (Equiv.summable_iff π).1 (summable_of_nonneg_of_tendsto_cesaroMean (fun n ↦ hx0 (π n)) hπ)
  refine hpos (hxs.of_nonneg_of_le (fun n ↦ posSmall_nonneg n) fun n ↦ ?_)
  simp only [posSmall, hx, hc, Pi.sub_apply]
  split_ifs with h1 h2 h2
  · exact absurd h1.1 (not_lt.2 h2.le)
  · simp
  · exact (hx0 n).trans_eq (by simp [hx, hc, h2])
  · exact (hx0 n).trans_eq (by simp [hx, hc, h2])

/-- With infinitely many zero terms, a `C₁`-convergent rearrangement and divergent small positive
terms, every real number is the `C₁`-sum of a rearrangement. -/
theorem rearrSums_eq_univ_of_infinite_zero (hz : {i | a i = 0}.Infinite)
    (hne : (rearrSums a).Nonempty) (hpos : ∀ ε > 0, ¬ Summable (posSmall ε a)) :
    rearrSums a = Set.univ :=
  Set.eq_univ_of_forall fun β ↦ mem_rearrSums_of_initAcc hz
    (initAcc_of_not_summable (not_summable_negPart hne (hpos 1 one_pos)) hpos β)

/-- Removing a sparse absolutely convergent subsequence of small positive terms produces infinitely
many zero terms and keeps the small positive terms divergent. -/
theorem exists_summable_sub_infinite_zero (hpos : ∀ ε > 0, ¬ Summable (posSmall ε a)) :
    ∃ c : ℕ → ℝ, Summable c ∧ {i | (a - c) i = 0}.Infinite ∧
      ∀ ε > 0, ¬ Summable (posSmall ε (a - c)) := by
  have hinf : ∀ k : ℕ, ∃ᶠ n in atTop, 0 < a n ∧ a n < (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    refine hpos _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
      (summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn ↦ ?_)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    simp only [posSmall, if_neg hn]
  obtain ⟨φ, hφ, hφa⟩ := extraction_forall_of_frequently hinf
  classical
  set c : ℕ → ℝ := fun n ↦ if n ∈ Set.range φ then a n else 0 with hc
  have hcφ : ∀ k, c (φ k) = a (φ k) := fun k ↦ by simp [hc]
  have hcs : Summable c := by
    refine (hφ.injective.summable_iff fun n hn ↦ by simp only [hc]; exact if_neg hn).1 ?_
    refine summable_geometric_two.of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_
    · simp only [Function.comp_apply, hcφ]
      exact (hφa k).1.le
    · simp only [Function.comp_apply, hcφ]
      exact (hφa k).2.le
  refine ⟨c, hcs, ?_, fun ε hε hs ↦ ?_⟩
  · refine (Set.infinite_range_of_injective hφ.injective).mono ?_
    rintro _ ⟨k, rfl⟩
    simp [hcφ]
  · refine hpos ε hε ((hs.add hcs).of_nonneg_of_le (fun n ↦ posSmall_nonneg n) fun n ↦ ?_)
    by_cases hn : n ∈ Set.range φ
    · obtain ⟨k, rfl⟩ := hn
      have h0 : posSmall ε (a - c) (φ k) = 0 := by simp [posSmall, hcφ]
      rw [h0, zero_add, hcφ]
      unfold posSmall
      split_ifs
      · exact le_rfl
      · exact (hφa k).1.le
    · have hc0 : c n = 0 := by simp only [hc]; exact if_neg hn
      have : posSmall ε (a - c) n = posSmall ε a n := by simp [posSmall, hc0]
      rw [this, hc0, add_zero]

/-- Divergent small positive terms and a `C₁`-convergent rearrangement give `R = ℝ`. -/
theorem rearrSums_eq_univ_of_posSmall (hne : (rearrSums a).Nonempty)
    (hpos : ∀ ε > 0, ¬ Summable (posSmall ε a)) : rearrSums a = Set.univ := by
  obtain ⟨c, hcs, hz, hpos'⟩ := exists_summable_sub_infinite_zero hpos
  have hR : rearrSums a = (fun σ ↦ σ + ∑' n, c n) '' rearrSums (a - c) := by
    rw [← rearrSums_add_of_summable hcs, sub_add_cancel]
  have hne' : (rearrSums (a - c)).Nonempty := by
    rw [hR] at hne
    exact hne.of_image
  rw [hR, rearrSums_eq_univ_of_infinite_zero hz hne' hpos', image_add_univ]

/-- **§2 of Bagemihl–Erdős.** If some rearrangement is `C₁`-convergent and, for every `ε > 0`, the
terms smaller than `ε` in absolute value are not summable, then every real number is the `C₁`-sum
of a rearrangement. -/
theorem smallTermsClaim : SmallTermsClaim := by
  intro a hne hsmall
  by_cases hp : ∀ ε > 0, ¬ Summable (posSmall ε a)
  · exact rearrSums_eq_univ_of_posSmall hne hp
  have hm : ∀ ε > 0, ¬ Summable (posSmall ε (-a)) := by
    intro ε hε hs
    push Not at hp
    obtain ⟨ε₁, hε₁, hs₁⟩ := hp
    set δ := min ε ε₁ with hδ
    apply hsmall δ (lt_min hε hε₁)
    have h1 : Summable (posSmall δ a) :=
      hs₁.of_nonneg_of_le (fun n ↦ posSmall_nonneg n) (posSmall_mono (min_le_right _ _))
    have h2 : Summable (posSmall δ (-a)) :=
      hs.of_nonneg_of_le (fun n ↦ posSmall_nonneg n) (posSmall_mono (min_le_left _ _))
    have heq : (fun n ↦ if |a n| < δ then a n else 0) = posSmall δ a - posSmall δ (-a) := by
      funext n
      simp only [posSmall, Pi.neg_apply, Pi.sub_apply]
      split_ifs <;> grind [abs_lt]
    rw [heq]
    exact h1.sub h2
  have hne' : (rearrSums (-a)).Nonempty := by
    obtain ⟨σ, hσ⟩ := hne
    exact ⟨-σ, mem_rearrSums_neg.2 (by rwa [neg_neg])⟩
  have h := rearrSums_eq_univ_of_posSmall hne' hm
  refine Set.eq_univ_of_forall fun σ ↦ ?_
  have : -σ ∈ rearrSums (-a) := h ▸ Set.mem_univ _
  rwa [mem_rearrSums_neg, neg_neg] at this

end Funktor.P28
