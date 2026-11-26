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
import FormalConjectures.ScottishBook.«11»

/-!
# Scottish Book Problem 11 (b): measurability of the coprime pairs depends on the measure

For a nonprincipal ultrafilter `U` on `ℕ` let `m_U` be the associated `0`-`1` measure. Two product
extensions of `m_U` are the diagonal measure (the image of `U` under `n ↦ (n, n)`) and the
iterated measure `U ⊗ U`.

* If `U` contains the set of even numbers, every product extension gives measure `0` to the
  coprime pairs, so the set is measurable.
* If `U` contains the set of primes, the diagonal measure gives `0` and the iterated measure gives
  `1`, so the set is not measurable.
-/

namespace Funktor.Open.P11

open ScottishBook11 Set Filter

section basic

variable {α : Type} (μ : FinAddMeasure α)

theorem measure_compl (s : Set α) : μ sᶜ = 1 - μ s := by
  have h := μ.union' s sᶜ disjoint_compl_right
  rw [union_compl_self, μ.univ'] at h
  linarith

theorem measure_mono {s t : Set α} (h : s ⊆ t) : μ s ≤ μ t := by
  have h' := μ.union' s (t \ s) disjoint_sdiff_right
  rw [union_sdiff_cancel h] at h'
  have := μ.nonneg' (t \ s)
  linarith

end basic

open Classical in
/-- The `0`-`1` measure associated with an ultrafilter. -/
noncomputable def ofUltrafilter {α : Type} (U : Ultrafilter α) : FinAddMeasure α where
  toFun s := if s ∈ U then 1 else 0
  nonneg' s := by split_ifs <;> norm_num
  univ' := if_pos univ_mem
  union' s t h := by
    have hst : ¬ (s ∈ U ∧ t ∈ U) := fun ⟨hs, ht⟩ ↦ by
      have h' := inter_mem hs ht
      rw [disjoint_iff_inter_eq_empty.mp h] at h'
      exact empty_notMem (U : Filter α) h'
    simp only [Ultrafilter.union_mem_iff]
    by_cases hs : s ∈ U <;> by_cases ht : t ∈ U <;> simp_all

theorem ofUltrafilter_of_mem {α : Type} {U : Ultrafilter α} {s : Set α} (h : s ∈ U) :
    ofUltrafilter U s = 1 := if_pos h

theorem ofUltrafilter_of_notMem {α : Type} {U : Ultrafilter α} {s : Set α} (h : s ∉ U) :
    ofUltrafilter U s = 0 := if_neg h

/-- A nonprincipal ultrafilter containing a given infinite set. -/
theorem exists_ultrafilter {S : Set ℕ} (hS : S.Infinite) :
    ∃ U : Ultrafilter ℕ, S ∈ U ∧ ∀ n, ({n} : Set ℕ) ∉ U := by
  have := hS.cofinite_inf_principal_neBot
  refine ⟨Ultrafilter.of (cofinite ⊓ 𝓟 S), ?_, fun n hn ↦ ?_⟩
  · exact Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self S))
  · have h1 : ({n} : Set ℕ)ᶜ ∈ Ultrafilter.of (cofinite ⊓ 𝓟 S) :=
      Ultrafilter.of_le _ (mem_inf_of_left (finite_singleton n).compl_mem_cofinite)
    have h2 := inter_mem hn h1
    rw [inter_compl_self] at h2
    exact empty_notMem _ h2

/-- The diagonal extension. -/
noncomputable def diag (U : Ultrafilter ℕ) : FinAddMeasure (ℕ × ℕ) :=
  ofUltrafilter (U.map fun n ↦ (n, n))

theorem diag_isProductExtension (U : Ultrafilter ℕ) :
    IsProductExtension (ofUltrafilter U) (diag U) := by
  intro A B
  have key : A ×ˢ B ∈ U.map (fun n ↦ (n, n)) ↔ A ∈ U ∧ B ∈ U := by
    rw [Ultrafilter.mem_map]
    exact inter_mem_iff (f := (U : Filter ℕ)) (s := A) (t := B)
  by_cases hA : A ∈ U <;> by_cases hB : B ∈ U <;>
    simp [diag, ofUltrafilter, key, hA, hB]

/-- The iterated ultrafilter `U ⊗ U`. -/
noncomputable def tensor (U : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  U.bind fun x ↦ U.map (Prod.mk x)

theorem mem_tensor {U : Ultrafilter ℕ} {S : Set (ℕ × ℕ)} :
    S ∈ tensor U ↔ {x | {y | (x, y) ∈ S} ∈ U} ∈ U :=
  Iff.rfl

theorem tensor_isProductExtension (U : Ultrafilter ℕ) :
    IsProductExtension (ofUltrafilter U) (ofUltrafilter (tensor U)) := by
  intro A B
  have key : A ×ˢ B ∈ tensor U ↔ A ∈ U ∧ B ∈ U := by
    rw [mem_tensor]
    by_cases hB : B ∈ U
    · have : {x | {y | (x, y) ∈ A ×ˢ B} ∈ U} = A := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, hB]
      rw [this]
      simp [hB]
    · have : {x | {y | (x, y) ∈ A ×ˢ B} ∈ U} = ∅ := by
        ext x
        by_cases hx : x ∈ A <;> simp [hx, hB]
      rw [this]
      simp [hB]
  by_cases hA : A ∈ U <;> by_cases hB : B ∈ U <;>
    simp [ofUltrafilter, key, hA, hB]

theorem diag_coprimePairs {U : Ultrafilter ℕ} (hU : ∀ n, ({n} : Set ℕ) ∉ U) :
    diag U coprimePairs = 0 := by
  apply ofUltrafilter_of_notMem
  rw [Ultrafilter.mem_map]
  have : (fun n : ℕ ↦ (n, n)) ⁻¹' coprimePairs = {1} := by
    ext n
    simp [coprimePairs]
  rw [this]
  exact hU 1

theorem tensor_coprimePairs {U : Ultrafilter ℕ} (hU : ∀ n, ({n} : Set ℕ) ∉ U)
    (hP : {p : ℕ | p.Prime} ∈ U) : ofUltrafilter (tensor U) coprimePairs = 1 := by
  apply ofUltrafilter_of_mem
  rw [mem_tensor]
  refine mem_of_superset hP fun p (hp : p.Prime) ↦ ?_
  have hp' : ({p} : Set ℕ)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hU p)
  refine mem_of_superset (inter_mem hP hp') fun q hq ↦ ?_
  exact (Nat.coprime_primes hp hq.1).mpr fun h ↦ hq.2 h.symm

/-- Scottish Book Problem 11 (b): the set of coprime pairs need not be measurable. -/
theorem part_b : type_of% scottish_book_11.parts.b := by
  intro h
  obtain ⟨U, hP, hU⟩ := exists_ultrafilter Nat.infinite_setOfPred_prime
  have hm : ∀ n, ofUltrafilter U {n} = 0 := fun n ↦ ofUltrafilter_of_notMem (hU n)
  have := h (ofUltrafilter U) hm (diag U) (ofUltrafilter (tensor U))
    (diag_isProductExtension U) (tensor_isProductExtension U)
  rw [diag_coprimePairs hU, tensor_coprimePairs hU hP] at this
  norm_num at this

/-- Scottish Book Problem 11 (b): for some measure the set of coprime pairs is measurable. -/
theorem b_measurable : type_of% scottish_book_11.variants.b_measurable := by
  have hinf : {n : ℕ | Even n}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
      (fun a b h ↦ by simpa using h) fun n ↦ even_two_mul n
  obtain ⟨U, hE, hU⟩ := exists_ultrafilter hinf
  refine ⟨ofUltrafilter U, fun n ↦ ofUltrafilter_of_notMem (hU n),
    ⟨diag U, diag_isProductExtension U⟩, ?_⟩
  have zero : ∀ μ : FinAddMeasure (ℕ × ℕ), IsProductExtension (ofUltrafilter U) μ →
      μ coprimePairs = 0 := by
    intro μ hμ
    have h1 : μ ({n | Even n} ×ˢ {n | Even n}) = 1 := by
      rw [hμ, ofUltrafilter_of_mem hE]; norm_num
    have h2 : coprimePairs ⊆ ({n : ℕ | Even n} ×ˢ {n : ℕ | Even n})ᶜ := by
      rintro ⟨x, y⟩ hxy ⟨hx, hy⟩
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 2)
        (even_iff_two_dvd.mp hx) (even_iff_two_dvd.mp hy) hxy
    have h3 := measure_mono μ h2
    rw [measure_compl, h1] at h3
    have h4 := μ.nonneg' coprimePairs
    linarith
  intro μ μ' hμ hμ'
  rw [zero μ hμ, zero μ' hμ']

end Funktor.Open.P11

#print axioms Funktor.Open.P11.part_b
#print axioms Funktor.Open.P11.b_measurable
