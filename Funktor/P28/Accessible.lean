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
import Mathlib
import FormalConjecturesForMathlib.Topology.Algebra.Order.ClosedSubgroup

/-!
# Numbers accessible by finite subsums

For a real sequence `a`, a number `β` is *initially accessible* if for every `ε > 0` and `n` there
is a finite set of indices containing `{0, …, n - 1}` whose subsum is `ε`-close to `β`, and
*terminally accessible* if there is such a set disjoint from `{0, …, n - 1}`. If `0` is initially
accessible, the initially accessible numbers form a closed additive subgroup of `ℝ`
(`accessibleSubgroup`, `isClosed_initAcc`). This is the combinatorial core of the case of sparse
nonzero terms in the theorem of Bagemihl and Erdős on rearrangements of `C₁`-summable series
(Scottish Book Problem 28); the argument follows the outline of their Lemmas 4–8.
-/

open Finset

namespace Funktor.P28

/-- `β` is initially accessible by `a`: subsums over finite supersets of any initial segment come
arbitrarily close to `β`. -/
def InitAcc (a : ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ ε > 0, ∀ n : ℕ, ∃ F : Finset ℕ, range n ⊆ F ∧ |∑ i ∈ F, a i - β| < ε

/-- `β` is terminally accessible by `a`: subsums over finite sets avoiding any initial segment come
arbitrarily close to `β`. -/
def TermAcc (a : ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ ε > 0, ∀ n : ℕ, ∃ F : Finset ℕ, Disjoint (range n) F ∧ |∑ i ∈ F, a i - β| < ε

variable {a : ℕ → ℝ} {α β γ : ℝ}

/-- If `0` and `α` are initially accessible, `-α` is terminally accessible. -/
theorem termAcc_neg (h0 : InitAcc a 0) (hα : InitAcc a α) : TermAcc a (-α) := by
  intro ε hε n
  obtain ⟨S, hnS, hS⟩ := hα (ε / 2) (by positivity) n
  obtain ⟨T, hST, hT⟩ := h0 (ε / 2) (by positivity) (S.sup id + 1)
  have hST' : S ⊆ T := (Finset.subset_range_sup_succ S).trans hST
  refine ⟨T \ S, disjoint_sdiff.mono_left hnS, ?_⟩
  rw [sum_sdiff_eq_sub hST']
  rw [sub_zero] at hT
  calc |∑ i ∈ T, a i - ∑ i ∈ S, a i - -α| = |∑ i ∈ T, a i - (∑ i ∈ S, a i - α)| := by ring_nf
    _ ≤ |∑ i ∈ T, a i| + |∑ i ∈ S, a i - α| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hT hS
    _ = ε := by ring

/-- If `γ` is terminally accessible, so is `2γ`. -/
theorem termAcc_two_mul (hγ : TermAcc a γ) : TermAcc a (2 * γ) := by
  intro ε hε n
  obtain ⟨S, hnS, hS⟩ := hγ (ε / 2) (by positivity) n
  obtain ⟨T, hST, hT⟩ := hγ (ε / 2) (by positivity) (max n (S.sup id + 1))
  have hdisj : Disjoint S T :=
    (disjoint_of_subset_left ((Finset.subset_range_sup_succ S).trans
      (range_subset_range.2 (le_max_right _ _))) hST)
  have hnT : Disjoint (range n) T :=
    disjoint_of_subset_left (range_subset_range.2 (le_max_left _ _)) hST
  refine ⟨S ∪ T, disjoint_union_right.2 ⟨hnS, hnT⟩, ?_⟩
  rw [sum_union hdisj]
  calc |∑ i ∈ S, a i + ∑ i ∈ T, a i - 2 * γ| = |(∑ i ∈ S, a i - γ) + (∑ i ∈ T, a i - γ)| := by
        ring_nf
    _ ≤ |∑ i ∈ S, a i - γ| + |∑ i ∈ T, a i - γ| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hS hT
    _ = ε := by ring

/-- An initially accessible number plus a terminally accessible one is initially accessible. -/
theorem initAcc_add_of_termAcc (hα : InitAcc a α) (hβ : TermAcc a β) : InitAcc a (α + β) := by
  intro ε hε n
  obtain ⟨S, hnS, hS⟩ := hα (ε / 2) (by positivity) n
  obtain ⟨T, hST, hT⟩ := hβ (ε / 2) (by positivity) (S.sup id + 1)
  have hdisj : Disjoint S T := disjoint_of_subset_left (Finset.subset_range_sup_succ S) hST
  refine ⟨S ∪ T, hnS.trans subset_union_left, ?_⟩
  rw [sum_union hdisj]
  calc |∑ i ∈ S, a i + ∑ i ∈ T, a i - (α + β)| = |(∑ i ∈ S, a i - α) + (∑ i ∈ T, a i - β)| := by
        ring_nf
    _ ≤ |∑ i ∈ S, a i - α| + |∑ i ∈ T, a i - β| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hS hT
    _ = ε := by ring

/-- If `0` and `α` are initially accessible, so is `-α`. -/
theorem initAcc_neg (h0 : InitAcc a 0) (hα : InitAcc a α) : InitAcc a (-α) := by
  have h := initAcc_add_of_termAcc hα (termAcc_two_mul (termAcc_neg h0 hα))
  convert h using 1
  ring

/-- If `0`, `β` and `γ` are initially accessible, so is `β + γ`. -/
theorem initAcc_add (h0 : InitAcc a 0) (hβ : InitAcc a β) (hγ : InitAcc a γ) :
    InitAcc a (β + γ) := by
  have hβ' : TermAcc a β := by
    have := termAcc_neg h0 (initAcc_neg h0 hβ)
    rwa [neg_neg] at this
  rw [add_comm]
  exact initAcc_add_of_termAcc hγ hβ'

/-- The initially accessible numbers form a closed set. -/
theorem isClosed_initAcc (a : ℕ → ℝ) : IsClosed {β | InitAcc a β} := by
  refine isClosed_iff_clusterPt.2 fun ℓ hℓ ↦ ?_
  intro ε hε n
  obtain ⟨μ, hμ, hμℓ⟩ : ∃ μ, InitAcc a μ ∧ |μ - ℓ| < ε / 2 := by
    have := (Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hℓ)) (ε / 2) (by positivity)
    obtain ⟨μ, hμ, hd⟩ := this
    exact ⟨μ, hμ, by rw [abs_sub_comm]; exact hd⟩
  obtain ⟨S, hnS, hS⟩ := hμ (ε / 2) (by positivity) n
  refine ⟨S, hnS, ?_⟩
  calc |∑ i ∈ S, a i - ℓ| = |(∑ i ∈ S, a i - μ) + (μ - ℓ)| := by ring_nf
    _ ≤ |∑ i ∈ S, a i - μ| + |μ - ℓ| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hS hμℓ
    _ = ε := by ring

/-- If `0` is initially accessible, the initially accessible numbers form an additive subgroup. -/
def accessibleSubgroup (a : ℕ → ℝ) (h0 : InitAcc a 0) : AddSubgroup ℝ where
  carrier := {β | InitAcc a β}
  zero_mem' := h0
  add_mem' hβ hγ := initAcc_add h0 hβ hγ
  neg_mem' hα := initAcc_neg h0 hα

/-- A closed additive subgroup of `ℝ` is `ℝ` or the set of integer multiples of one number. -/
theorem eq_univ_or_eq_range_of_isClosed (G : AddSubgroup ℝ) (hG : IsClosed (G : Set ℝ)) :
    (G : Set ℝ) = Set.univ ∨ ∃ β : ℝ, (G : Set ℝ) = Set.range fun x : ℤ ↦ β * x := by
  rcases G.eq_top_or_exists_eq_zmultiples_of_isClosed hG with rfl | ⟨β, rfl⟩
  · exact Or.inl AddSubgroup.coe_top
  · refine Or.inr ⟨β, ?_⟩
    ext y
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    simp [zsmul_eq_mul, mul_comm]

end Funktor.P28
