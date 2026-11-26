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
import Funktor.Open.P71.Sufficiency

/-!
# Scottish Book Problem 71: both sides of the characterisation are inhabited

Sanity checks for `preservesDensity_iff`. The identity preserves densities and does not satisfy
Coquet's condition (`not_coquetCondition_one`). Here we show that the other side is inhabited as
well: a permutation that maps the even numbers (density `1 / 2`) onto the set `{m | 3 ∣ m + 1}`
(density `1 / 3`) does not preserve densities, hence satisfies Coquet's condition.

* `exists_perm_image_eq`: any infinite co-infinite set of naturals is mapped onto any other by
  some permutation.
* `exists_not_preservesDensity`, `exists_coquetCondition`.
-/

open Filter Topology Finset

namespace Funktor.Open.P71

open ScottishBook71

/-- Any infinite co-infinite set of natural numbers is mapped onto any other such set by a
permutation of `ℕ`. -/
theorem exists_perm_image_eq {A B : Set ℕ} (hA : A.Infinite) (hA' : Aᶜ.Infinite)
    (hB : B.Infinite) (hB' : Bᶜ.Infinite) : ∃ f : Equiv.Perm ℕ, f '' A = B := by
  classical
  have := hA.to_subtype
  have := hA'.to_subtype
  have := hB.to_subtype
  have := hB'.to_subtype
  obtain ⟨eA⟩ : Nonempty (A ≃ B) := nonempty_equiv_of_countable
  obtain ⟨eC⟩ : Nonempty ((Aᶜ : Set ℕ) ≃ (Bᶜ : Set ℕ)) := nonempty_equiv_of_countable
  refine ⟨(Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr eA eC).trans (Equiv.Set.sumCompl B)),
    ?_⟩
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp [Equiv.Set.sumCompl_symm_apply_of_mem ha]
  · intro hb
    refine ⟨(eA.symm ⟨b, hb⟩ : ℕ), (eA.symm ⟨b, hb⟩).2, ?_⟩
    simp [Equiv.Set.sumCompl_symm_apply_of_mem (eA.symm ⟨b, hb⟩).2]

theorem hasDensity_third : {m : ℕ | 3 ∣ m + 1}.HasDensity (1 / 3) := by
  classical
  have hcnt : ∀ n, cnt {m : ℕ | 3 ∣ m + 1} n = n / 3 := by
    intro n
    unfold cnt
    convert Nat.card_multiples n 3 using 3
    rfl
  rw [Set.HasDensity]
  simp only [partialDensity_eq, hcnt]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  have h2 : n < 3 * (n / 3) + 3 := by omega
  have h1' : (3 : ℝ) * (n / 3 : ℕ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) < 3 * (n / 3 : ℕ) + 3 := by exact_mod_cast h2
  have hε' : 1 < ε * n := by
    rw [div_lt_iff₀ hε] at hn₀
    have h3 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn0
    have h4 := mul_le_mul_of_nonneg_right h3 hε.le
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnr]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnr]
    nlinarith

/-- There is a permutation of `ℕ` that maps a set of density `1 / 2` onto a set of density
`1 / 3`. -/
theorem exists_image_density :
    ∃ (f : Equiv.Perm ℕ) (A : Set ℕ), A.HasDensity (1 / 2) ∧ (f '' A).HasDensity (1 / 3) := by
  have hA := Nat.hasDensity_even
  have hB := hasDensity_third
  obtain ⟨f, hf⟩ := exists_perm_image_eq
    (Nat.infinite_of_hasDensity_pos hA (by norm_num))
    (Nat.infinite_of_hasDensity_pos hA.compl (by norm_num))
    (Nat.infinite_of_hasDensity_pos hB (by norm_num))
    (Nat.infinite_of_hasDensity_pos hB.compl (by norm_num))
  exact ⟨f, _, hA, hf ▸ hB⟩

/-- Coquet's condition is satisfiable. -/
theorem exists_coquetCondition : ∃ f : Equiv.Perm ℕ, CoquetCondition f := by
  obtain ⟨f, A, hA, hfA⟩ := exists_image_density
  refine ⟨f, coquet_of_not_hasDensity f hA fun h => ?_⟩
  have := tendsto_nhds_unique h hfA
  norm_num at this

/-- Not every permutation of `ℕ` preserves densities. -/
theorem exists_not_preservesDensity : ∃ f : Equiv.Perm ℕ, ¬ PreservesDensity f := by
  obtain ⟨f, hf⟩ := exists_coquetCondition
  exact ⟨f, coquet f hf⟩

end Funktor.Open.P71
