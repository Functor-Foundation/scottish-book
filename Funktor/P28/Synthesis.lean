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
import Funktor.P28.Sparse

/-!
# Synthesis of the cases (conditional)

The theorem of Bagemihl and Erdős follows from the case of sparse nonzero terms
(`rearrSums_eq_univ_or_zmultiples`) and two claims that give `R = ℝ`:
* `SmallTermsClaim` (their §2): if some rearrangement is `C₁`-convergent and, for every `ε > 0`,
  the terms smaller than `ε` in absolute value have a divergent sum of absolute values;
* `DenseTermsClaim` (their §3): if the nonzero terms are bounded away from `0` and some
  `C₁`-convergent rearrangement has no long gaps of zeros.

`rearrSums_eq_range_of_claims` reduces Scottish Book Problem 28 to these two claims. The case split
reorganizes §5 of the paper: as there, we remove the small terms (an absolutely convergent series,
which only translates `R`) and move the `C₁`-sum to `0` by changing one term; the first split is by
summability of the small terms (instead of accumulation points), and the second distinguishes
whether every `C₁`-convergent rearrangement, not only the given series, has long gaps of zeros.
A nonempty `R` different from `ℝ` is then `{β x + σ : x ∈ ℤ}`; the assumption that `R` has at
least two points is not needed.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- Claim of §2 of Bagemihl–Erdős: many small terms make every number a `C₁`-sum. -/
def SmallTermsClaim : Prop :=
  ∀ a : ℕ → ℝ, (rearrSums a).Nonempty →
    (∀ ε > 0, ¬ Summable fun n ↦ if |a n| < ε then a n else 0) → rearrSums a = Set.univ

/-- Claim of §3 of Bagemihl–Erdős: dense terms bounded away from `0` make every number a
`C₁`-sum. -/
def DenseTermsClaim : Prop :=
  ∀ a : ℕ → ℝ, (∃ δ > 0, ∀ n, a n ≠ 0 → δ ≤ |a n|) →
    ∀ (π : Equiv.Perm ℕ) (σ : ℝ), Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 σ) →
      ¬ HasGaps (a ∘ π) → rearrSums a = Set.univ

lemma image_add_univ (c : ℝ) : (fun σ : ℝ ↦ σ + c) '' Set.univ = Set.univ :=
  Set.image_univ_of_surjective (add_right_surjective c)

/-- **Bagemihl–Erdős, conditionally on §2 and §3.** A nonempty set of `C₁`-sums of rearrangements
other than `ℝ` is an arithmetic progression `{β x + d : x ∈ ℤ}` (possibly with `β = 0`). -/
theorem rearrSums_eq_range_of_claims (hsmallC : SmallTermsClaim) (hdenseC : DenseTermsClaim)
    {a : ℕ → ℝ} (hne : (rearrSums a).Nonempty) (hne' : rearrSums a ≠ Set.univ) :
    ∃ β d : ℝ, rearrSums a = Set.range fun x : ℤ ↦ β * x + d := by
  -- remove the small terms
  by_cases hsmall : ∃ ε > 0, Summable fun n ↦ if |a n| < ε then a n else 0
  swap
  · push Not at hsmall
    exact absurd (hsmallC a hne hsmall) hne'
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
  -- the terms of `a₂` are bounded away from `0`
  have hδ : ∃ δ > 0, ∀ n, a₂ n ≠ 0 → δ ≤ |a₂ n| := by
    by_cases h0' : a₂ 0 = 0
    · refine ⟨ε, hε, fun n hn ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact absurd h0' hn
      · have hn' : a₂ n = a₁ n := by
          simp only [ha₂, he, Pi.sub_apply, if_neg hn0.ne', sub_zero]
        rw [hn'] at hn ⊢
        obtain ⟨h1, h2⟩ := ha₁big n hn
        rwa [h2]
    · refine ⟨min ε |a₂ 0|, lt_min hε (abs_pos.2 h0'), fun n hn ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact min_le_right _ _
      · have hn' : a₂ n = a₁ n := by
          simp only [ha₂, he, Pi.sub_apply, if_neg hn0.ne', sub_zero]
        rw [hn'] at hn ⊢
        obtain ⟨h1, h2⟩ := ha₁big n hn
        rw [h2]
        exact (min_le_left _ _).trans h1
  have huniv : rearrSums a₂ ≠ Set.univ := by
    intro h
    apply hne'
    rw [hR, hR₁, h, image_add_univ, image_add_univ]
  -- dense or sparse nonzero terms
  by_cases hdense : ∃ (π : Equiv.Perm ℕ) (σ' : ℝ),
      Tendsto (cesaroMean (a₂ ∘ π)) atTop (𝓝 σ') ∧ ¬ HasGaps (a₂ ∘ π)
  · obtain ⟨π, σ', hπ, hng⟩ := hdense
    exact absurd (hdenseC a₂ hδ π σ' hπ hng) huniv
  push Not at hdense
  rcases rearrSums_eq_univ_or_zmultiples h0 hdense with h | ⟨β, hβ⟩
  · exact absurd h huniv
  refine ⟨β, σ₁ + ∑' n, b n, ?_⟩
  rw [hR, hR₁, hβ, ← Set.range_comp, ← Set.range_comp]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

end Funktor.P28
