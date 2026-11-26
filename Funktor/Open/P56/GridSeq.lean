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
import Funktor.Open.P56.Transfer

/-!
# Scottish Book Problem 56: the grid sequence

If the mixed differences at `0` of order `j` are unbounded on small tuples, while those of all
orders `> j` are bounded on small tuples, then `F` has the weak blow-up property. The sequence
consists of the blocks `{∑_{i ∈ S} hₖ i : S ⊆ {0, …, j-1}}` for tuples `hₖ → 0` with
`|mixedDiff j hₖ F 0| > k`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weak_of_order (F : E → ℝ) (j : ℕ) {ε₀ M₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbd : ∀ i, j < i → ∀ h : ℕ → E, (∀ t < i, ‖h t‖ < ε₀) → |mixedDiff i h F 0| ≤ M₀)
    (hunb : ∀ ε > 0, ∀ M : ℝ, ∃ h : ℕ → E, (∀ t < j, ‖h t‖ < ε) ∧ M < |mixedDiff j h F 0|) :
    HasWeakBlowUpSequence F := by
  have key : ∀ k : ℕ, ∃ h : ℕ → E, (∀ t < j, ‖h t‖ < 1 / ((k : ℝ) + 1)) ∧
      (k : ℝ) < |mixedDiff j h F 0| := fun k ↦ hunb _ (by positivity) k
  choose hk hsmall hlarge using key
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ j := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcard : Fintype.card ↥((range j).powerset) = N := by
    rw [Fintype.card_coe, card_powerset, card_range, hN]
  let e : ↥((range j).powerset) ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let x : ℕ → E := fun n ↦
    ∑ i ∈ (e.symm ⟨n % N, Nat.mod_lt n hNpos⟩ : Finset ℕ), hk (n / N) i
  have hxnorm : ∀ n, ‖x n‖ ≤ (j : ℝ) * (1 / (((n / N : ℕ) : ℝ) + 1)) := by
    intro n
    have hS : (e.symm ⟨n % N, Nat.mod_lt n hNpos⟩ : Finset ℕ) ⊆ range j :=
      mem_powerset.mp (e.symm ⟨n % N, Nat.mod_lt n hNpos⟩).2
    have h1 : ‖x n‖ ≤ ∑ i ∈ (e.symm ⟨n % N, Nat.mod_lt n hNpos⟩ : Finset ℕ),
        1 / (((n / N : ℕ) : ℝ) + 1) :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ (hsmall (n / N) i (mem_range.mp (hS hi))).le)
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ((e.symm ⟨n % N, Nat.mod_lt n hNpos⟩ : Finset ℕ).card : ℝ) ≤ (j : ℝ) := by
      have := card_le_card hS
      rw [card_range] at this
      exact_mod_cast this
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hx : ∀ (k : ℕ) (S : Finset ℕ) (hS : S ∈ (range j).powerset),
      x ((e ⟨S, hS⟩ : ℕ) + k * N) = ∑ i ∈ S, hk k i := by
    intro k S hS
    have h1 : ((e ⟨S, hS⟩ : ℕ) + k * N) % N = (e ⟨S, hS⟩ : ℕ) := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e ⟨S, hS⟩).2]
    have h2 : ((e ⟨S, hS⟩ : ℕ) + k * N) / N = k := by
      rw [Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (e ⟨S, hS⟩).2, zero_add]
    simp only [x, h1, h2, Fin.eta, Equiv.symm_apply_apply]
  refine ⟨x, ?_, fun y C ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((j : ℝ) / ε)
    refine ⟨K * N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hK' : K ≤ n / N := (Nat.le_div_iff_mul_le hNpos).mpr hn
    have hK'' : (K : ℝ) ≤ ((n / N : ℕ) : ℝ) := by exact_mod_cast hK'
    have h1 : (j : ℝ) * (1 / (((n / N : ℕ) : ℝ) + 1)) < ε := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    exact (hxnorm n).trans_lt h1
  · rw [Filter.frequently_atTop]
    intro a
    by_contra hall
    push Not at hall
    obtain ⟨Cy, hCy⟩ := transfer F j hε₀ hbd y
    obtain ⟨k, hka, hkε, hkC⟩ : ∃ k : ℕ, a ≤ k ∧ 1 / ((k : ℝ) + 1) < ε₀ ∧
        2 ^ j * |C| + Cy ≤ (k : ℝ) := by
      refine ⟨max a (max ⌈1 / ε₀⌉₊ ⌈2 ^ j * |C| + Cy⌉₊), le_max_left _ _, ?_, ?_⟩
      · have h1 : 1 / ε₀ ≤ (⌈1 / ε₀⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈1 / ε₀⌉₊ : ℕ) : ℝ) ≤
            ((max a (max ⌈1 / ε₀⌉₊ ⌈2 ^ j * |C| + Cy⌉₊) : ℕ) : ℝ) := by
          exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
        rw [div_lt_iff₀ (by positivity)]
        rw [div_le_iff₀ hε₀] at h1
        nlinarith
      · have h1 : 2 ^ j * |C| + Cy ≤ (⌈2 ^ j * |C| + Cy⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈2 ^ j * |C| + Cy⌉₊ : ℕ) : ℝ) ≤
            ((max a (max ⌈1 / ε₀⌉₊ ⌈2 ^ j * |C| + Cy⌉₊) : ℕ) : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
        linarith
    have hsm : ∀ t < j, ‖hk k t‖ < ε₀ := fun t ht ↦ (hsmall k t ht).trans hkε
    have h1 := hCy (hk k) hsm
    have h2 : |mixedDiff j (hk k) F y| ≤ 2 ^ j * C := by
      refine grid_bound j (hk k) F y fun S hS ↦ ?_
      have h3 := hall ((e ⟨S, hS⟩ : ℕ) + k * N) (by
        have : k ≤ k * N := Nat.le_mul_of_pos_right k hNpos
        omega)
      rw [hx k S hS, add_comm] at h3
      exact h3
    have h3 := abs_sub_abs_le_abs_sub (mixedDiff j (hk k) F 0) (mixedDiff j (hk k) F y)
    rw [abs_sub_comm] at h3
    have h4 : (2 : ℝ) ^ j * C ≤ 2 ^ j * |C| :=
      mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
    linarith [hlarge k]

end Funktor.Open.P56

#print axioms Funktor.Open.P56.weak_of_order
