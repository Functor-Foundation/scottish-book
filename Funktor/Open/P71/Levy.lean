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
# Scottish Book Problem 71: the Lévy group

A known result (formalisation, not a new theorem): a permutation `f` of `ℕ` for which the number
of `n < N` with `f n ≥ N` is `o(N)` maps every set of density `d` onto a set of density `d`.

Direct proof. With `E_N = {i | f i < N}` we have `#E_N = N = #[0, N)`, so the two differences
`E_N \ [0, N)` and `[0, N) \ E_N = {n < N | f n ≥ N}` have the same size `r N`. Hence
`#(A ∩ E_N)` and `#(A ∩ [0, N))` differ by at most `r N = o(N)`.

* `levy_group_same_density`: the image of a set of density `d` has density `d`.
* `levy_group`: the statement `scottish_book_71.variants.levy_group`.
-/

open Filter Topology Finset

namespace Funktor.Open.P71

open ScottishBook71

/-- Counting in two finite sets: the counts differ by at most the size of the difference. -/
theorem cntIn_le_add (E F : Finset ℕ) (X : Set ℕ) : cntIn E X ≤ cntIn F X + #(E \ F) := by
  classical
  unfold cntIn
  have h : {i ∈ E | i ∈ X} ⊆ {i ∈ F | i ∈ X} ∪ (E \ F) := by
    intro i hi
    rw [mem_filter] at hi
    rw [mem_union, mem_filter, Finset.mem_sdiff]
    by_cases hF : i ∈ F
    · exact Or.inl ⟨hF, hi.2⟩
    · exact Or.inr ⟨hi.1, hF⟩
  exact (card_le_card h).trans (card_union_le _ _)

/-- A permutation of the Lévy group maps a set of density `d` onto a set of density `d`. -/
theorem levy_group_same_density (f : Equiv.Perm ℕ)
    (hf : Tendsto (fun N : ℕ ↦ ({n : ℕ | n < N ∧ N ≤ f n}.ncard : ℝ) / N) atTop (𝓝 0))
    {A : Set ℕ} {d : ℝ} (hd : A.HasDensity d) : (f '' A).HasDensity d := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ N, r N = #(range N \ (range N).image f.symm) :=
    ⟨_, fun _ => rfl⟩
  have hrset : ∀ N, {n : ℕ | n < N ∧ N ≤ f n}.ncard = r N := by
    intro N
    rw [hr, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq, coe_sdiff, Set.mem_sdiff, mem_coe, mem_range, mem_image_symm,
      not_lt]
  have hcard : ∀ N, #((range N).image f.symm) = #(range N) := fun N =>
    card_image_of_injective _ f.symm.injective
  have h1 : ∀ N, cnt (f '' A) N ≤ cnt A N + r N := by
    intro N
    rw [cnt_image, cnt_eq_cntIn, hr, ← card_sdiff_comm (hcard N)]
    exact cntIn_le_add ((range N).image f.symm) (range N) A
  have h2 : ∀ N, cnt A N ≤ cnt (f '' A) N + r N := by
    intro N
    rw [cnt_image, cnt_eq_cntIn, hr]
    exact cntIn_le_add (range N) ((range N).image f.symm) A
  rw [Set.HasDensity] at hd ⊢
  simp only [partialDensity_eq] at hd ⊢
  simp only [hrset] at hf
  have hlo : Tendsto (fun N : ℕ => (cnt A N : ℝ) / N - (r N : ℝ) / N) atTop (𝓝 d) := by
    have := hd.sub hf
    rwa [sub_zero] at this
  have hhi : Tendsto (fun N : ℕ => (cnt A N : ℝ) / N + (r N : ℝ) / N) atTop (𝓝 d) := by
    have := hd.add hf
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun N => ?_) (fun N => ?_)
  · have h' : (cnt A N : ℝ) ≤ cnt (f '' A) N + r N := by exact_mod_cast h2 N
    show (cnt A N : ℝ) / N - (r N : ℝ) / N ≤ (cnt (f '' A) N : ℝ) / N
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  · have h' : (cnt (f '' A) N : ℝ) ≤ cnt A N + r N := by exact_mod_cast h1 N
    show (cnt (f '' A) N : ℝ) / N ≤ (cnt A N : ℝ) / N + (r N : ℝ) / N
    rw [← add_div]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg N)

/-- The permutations of the Lévy group have the property of Problem 71. This is the statement
`scottish_book_71.variants.levy_group`. -/
theorem levy_group : type_of% @scottish_book_71.variants.levy_group := by
  rintro f hf A ⟨d, hd⟩
  exact ⟨d, levy_group_same_density f hf hd⟩

end Funktor.Open.P71
