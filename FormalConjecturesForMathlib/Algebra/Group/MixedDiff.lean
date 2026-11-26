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

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Mixed differences and the Fréchet–Đoković identity

For a function `F : E → ℝ` on a real vector space and increments `h 0, …, h (n - 1)`, the mixed
difference `Δ_{h 0} ⋯ Δ_{h (n-1)} F (x)` is the alternating sum over subsets
`∑_{S ⊆ {0, …, n-1}} (-1)^(|S| + n) F (x + ∑_{i ∈ S} h i)`.

## Main statements

* `mixedDiff_succ`: the recursion `Δ_{h 0} ⋯ Δ_{h n} F (x) = Δ⋯ F (x + h n) - Δ⋯ F (x)`.
* `Finset.sum_powerset_neg_one_pow_card_mul_eq_zero`: a signed sum over subsets vanishes if the
  summand ignores one index; it follows from `Finset.sum_powerset_insert_neg_one_pow_card_mul`
  (splitting off the subsets containing a point) and
  `Finset.sum_powerset_insert_neg_one_pow_card_mul_eq_zero`.
* `mixedDiff_eq_zero_of_pure` (Fréchet, Đoković): if all `n`-th differences with a single
  increment vanish, then all mixed `n`-th differences vanish.

## References

* M. Fréchet, *Une définition fonctionnelle des polynomes*, Nouv. Ann. Math. (4) 9 (1909).
* D. Ž. Đoković, *A representation theorem for `(X₁ - 1)(X₂ - 1) ⋯ (Xₙ - 1)` and its
  applications*, Ann. Polon. Math. 22 (1969), 189–198.
-/

@[expose] public section

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The mixed difference `Δ_{h 0} ⋯ Δ_{h (n-1)} F (x)`, as an alternating sum over subsets. -/
noncomputable def mixedDiff (n : ℕ) (h : ℕ → E) (F : E → ℝ) (x : E) : ℝ :=
  ∑ S ∈ (range n).powerset, (-1 : ℝ) ^ (S.card + n) * F (x + ∑ i ∈ S, h i)

omit [Module ℝ E] in
theorem mixedDiff_zero (h : ℕ → E) (F : E → ℝ) (x : E) : mixedDiff 0 h F x = F x := by
  simp [mixedDiff]

omit [Module ℝ E] in
theorem mixedDiff_succ (n : ℕ) (h : ℕ → E) (F : E → ℝ) (x : E) :
    mixedDiff (n + 1) h F x = mixedDiff n h F (x + h n) - mixedDiff n h F x := by
  unfold mixedDiff
  rw [range_add_one, sum_powerset_insert notMem_range_self, sub_eq_add_neg, add_comm]
  congr 1
  · refine sum_congr rfl fun S hS ↦ ?_
    have hn : n ∉ S := fun h' ↦ notMem_range_self (mem_powerset.mp hS h')
    rw [card_insert_of_notMem hn, sum_insert hn]
    congr 1
    · rw [show S.card + 1 + (n + 1) = S.card + n + 2 by ring, pow_add]
      simp
    · rw [add_assoc]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [show S.card + (n + 1) = S.card + n + 1 by ring, pow_succ]
    ring

/-- A signed sum over the subsets of `insert a T` splits into the signed sum over the subsets of
`T` of the differences `g S - g (insert a S)`. -/
theorem Finset.sum_powerset_insert_neg_one_pow_card_mul {α R : Type*} [DecidableEq α]
    [CommRing R] {a : α} {T : Finset α} (ha : a ∉ T) (g : Finset α → R) :
    ∑ S ∈ (insert a T).powerset, (-1 : R) ^ S.card * g S =
      ∑ S ∈ T.powerset, (-1 : R) ^ S.card * (g S - g (insert a S)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [card_insert_of_notMem fun h ↦ ha (mem_powerset.1 hS h), pow_succ]
  ring

/-- A signed sum over the subsets of `insert a T` vanishes if the summand does not change when `a`
is added to a subset of `T`. -/
theorem Finset.sum_powerset_insert_neg_one_pow_card_mul_eq_zero {α R : Type*} [DecidableEq α]
    [CommRing R] {a : α} {T : Finset α} (ha : a ∉ T) (g : Finset α → R)
    (hg : ∀ S ⊆ T, g (insert a S) = g S) :
    ∑ S ∈ (insert a T).powerset, (-1 : R) ^ S.card * g S = 0 := by
  rw [Finset.sum_powerset_insert_neg_one_pow_card_mul ha]
  exact sum_eq_zero fun S hS ↦ by rw [hg S (mem_powerset.1 hS), sub_self, mul_zero]

omit [Module ℝ E] in
/-- A signed sum over all subsets of `range n` vanishes if the summand does not depend on whether
a fixed index `i₀ < n` belongs to the subset. -/
theorem Finset.sum_powerset_neg_one_pow_card_mul_eq_zero {n i₀ : ℕ} (hi₀ : i₀ ∈ range n)
    (g : Finset ℕ → ℝ)
    (hg : ∀ S, i₀ ∉ S → g (insert i₀ S) = g S) :
    ∑ S ∈ (range n).powerset, (-1 : ℝ) ^ S.card * g S = 0 := by
  rw [← insert_erase hi₀]
  exact Finset.sum_powerset_insert_neg_one_pow_card_mul_eq_zero (notMem_erase i₀ _) g
    fun S hS ↦ hg S fun h ↦ notMem_erase i₀ _ (hS h)

/-- The points `x + ∑_{i ∈ S} (1 - j / (i + 1)) • h i` of Đoković's argument. -/
noncomputable def djokovicPt (x : E) (h : ℕ → E) (S : Finset ℕ) (j : ℕ) : E :=
  x + ∑ i ∈ S, (1 - (j : ℝ) / ((i : ℝ) + 1)) • h i

/-- For fixed `S` the points `djokovicPt x h S j` are equally spaced on a line. -/
theorem djokovicPt_eq (x : E) (h : ℕ → E) (S : Finset ℕ) (j : ℕ) :
    djokovicPt x h S j = (x + ∑ i ∈ S, h i) + (j : ℝ) • -∑ i ∈ S, (1 / ((i : ℝ) + 1)) • h i := by
  rw [djokovicPt, smul_neg, smul_sum, add_assoc, ← sub_eq_add_neg, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  module

theorem djokovicPt_zero (x : E) (h : ℕ → E) (S : Finset ℕ) :
    djokovicPt x h S 0 = x + ∑ i ∈ S, h i := by
  simp [djokovicPt]

/-- The index `j - 1` does not move the point `djokovicPt x h S j`. -/
theorem djokovicPt_insert_sub_one {j : ℕ} (hj : j ≠ 0) (x : E) (h : ℕ → E) {S : Finset ℕ}
    (hS : j - 1 ∉ S) : djokovicPt x h (insert (j - 1) S) j = djokovicPt x h S j := by
  have hz : (1 - (j : ℝ) / (((j - 1 : ℕ) : ℝ) + 1)) = 0 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hj), Nat.cast_one, sub_add_cancel,
      div_self (Nat.cast_ne_zero.2 hj), sub_self]
  unfold djokovicPt
  rw [sum_insert hS, hz, zero_smul, zero_add]

/-- **Fréchet–Djoković**: if the `n`-th differences with a single increment vanish, then so do
the mixed `n`-th differences. -/
theorem mixedDiff_eq_zero_of_pure {F : E → ℝ} {n : ℕ}
    (hpure : ∀ x k : E, ∑ j ∈ range (n + 1), ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ)) *
      F (x + (j : ℝ) • k) = 0) (h : ℕ → E) (x : E) : mixedDiff n h F x = 0 := by
  have total : ∑ S ∈ (range n).powerset, (-1 : ℝ) ^ S.card *
      ∑ j ∈ range (n + 1), ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ)) * F (djokovicPt x h S j) = 0 :=
    sum_eq_zero fun S _ ↦ by simp_rw [djokovicPt_eq]; rw [hpure, mul_zero]
  simp_rw [mul_sum] at total
  rw [sum_comm, sum_eq_single 0] at total
  · -- the term `j = 0` is the mixed difference
    rw [mixedDiff, ← total]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [djokovicPt_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_add]
    ring
  · -- the terms `j ≠ 0` vanish: the index `j - 1` does not move the points
    intro j hj hj0
    have hi₀ : j - 1 ∈ range n := by rw [mem_range] at hj ⊢; omega
    calc _ = ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ)) *
          ∑ S ∈ (range n).powerset, (-1 : ℝ) ^ S.card * F (djokovicPt x h S j) := by
          rw [mul_sum]; exact sum_congr rfl fun S _ ↦ by ring
      _ = 0 := by
        rw [Finset.sum_powerset_neg_one_pow_card_mul_eq_zero hi₀ _
          fun S hS ↦ by rw [djokovicPt_insert_sub_one hj0 x h hS], mul_zero]
  · exact fun h0 ↦ absurd (mem_range.mpr n.succ_pos) h0
