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
import FormalConjectures.ScottishBook.«13»

/-!
# Scottish Book Problem 13: the literal question has a negative answer

Proof of `ScottishBook13.scottish_book_13`. The preimage map `F(K) = {n : ⌊n/2⌋ ∈ K}` is a
homomorphism (exactly, not only modulo finite sets). If `f '' K ≡ F K` for all `K`, take
`K₁ = {k : f k odd}`: `F K₁` contains `2k` for `k ∈ K₁`, while `f '' K₁` has only odd elements, so
`K₁` is finite; symmetrically `K₁ᶜ` is finite, which is absurd.

Proof of `ScottishBook13.scottish_book_13.variants.preimage` (the ultrafilter homomorphism of
R. Laver's commentary in the 2015 edition, with a direct argument instead of counting):
`F(K) = ℕ` if `K` is in the hyperfilter `U` of `ℕ`, `F(K) = ∅` otherwise. If `f⁻¹(K) ≡ F(K)` for
all `K`, then `range f ∈ U`, so `range f` is infinite; split it into two disjoint infinite parts.
One of them is not in `U`, so its preimage is finite, but it is infinite because the part lies in
the range of `f`.
-/

open ScottishBook13

namespace Funktor.ScottishBook13

/-- The example: preimage under `n ↦ n / 2`. -/
def F₀ (K : Set ℕ) : Set ℕ := (fun n ↦ n / 2) ⁻¹' K

lemma aEq_refl (A : Set ℕ) : AEq A A := by simp [AEq]

lemma finite_F₀ {S : Set ℕ} (hS : S.Finite) : (F₀ S).Finite := by
  refine hS.preimage' fun b _ ↦ (Set.finite_Iic (2 * b + 1)).subset fun n hn ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
  simp only [Set.mem_Iic]
  omega

lemma isHomMod_F₀ : IsHomMod F₀ := by
  refine ⟨fun A B h ↦ ?_, fun A B ↦ ?_, fun A ↦ ?_⟩
  · have : symmDiff (F₀ A) (F₀ B) = F₀ (symmDiff A B) := (Set.preimage_symmDiff _ _).symm
    rw [AEq, this]
    exact finite_F₀ h
  · rw [show F₀ (A ∪ B) = F₀ A ∪ F₀ B from Set.preimage_union]; exact aEq_refl _
  · rw [show F₀ Aᶜ = (F₀ A)ᶜ from Set.preimage_compl]; exact aEq_refl _

lemma not_isTrivial_F₀ : ¬ IsTrivial F₀ := by
  rintro ⟨f, hf⟩
  set K₁ : Set ℕ := {k | f k % 2 = 1}
  have h1 : K₁.Finite := by
    have hsub : (fun k ↦ 2 * k) '' K₁ ⊆ symmDiff (f '' K₁) (F₀ K₁) := by
      rintro _ ⟨k, hk, rfl⟩
      refine Or.inr ⟨?_, ?_⟩
      · show (2 * k) / 2 ∈ K₁
        rwa [Nat.mul_div_cancel_left _ two_pos]
      · rintro ⟨j, hj, hjk⟩
        have h' : f j % 2 = 1 := hj
        rw [hjk] at h'
        simp only at h'
        omega
    exact ((hf K₁).subset hsub).of_finite_image
      (fun a _ b _ h ↦ by simpa using h)
  have h0 : K₁ᶜ.Finite := by
    have hsub : (fun k ↦ 2 * k + 1) '' K₁ᶜ ⊆ symmDiff (f '' K₁ᶜ) (F₀ K₁ᶜ) := by
      rintro _ ⟨k, hk, rfl⟩
      refine Or.inr ⟨?_, ?_⟩
      · show (2 * k + 1) / 2 ∈ K₁ᶜ
        rwa [show (2 * k + 1) / 2 = k by omega]
      · rintro ⟨j, hj, hjk⟩
        have h' : ¬ f j % 2 = 1 := hj
        rw [hjk] at h'
        simp only at h'
        omega
    exact ((hf K₁ᶜ).subset hsub).of_finite_image
      (fun a _ b _ h ↦ by simpa using h)
  exact Set.infinite_univ (by simpa using h1.union h0)

/-- Scottish Book Problem 13 (Ulam), literal reading: the negative answer. -/
theorem scottish_book_13 : ¬ ∀ F : Set ℕ → Set ℕ, IsHomMod F → IsTrivial F :=
  fun H ↦ not_isTrivial_F₀ (H F₀ isHomMod_F₀)

section Laver

open Filter

/-- The ultrafilter homomorphism of Laver's commentary, for the hyperfilter of `ℕ`. -/
def Fᵤ (K : Set ℕ) : Set ℕ := {_n | K ∈ hyperfilter ℕ}

lemma mem_hyperfilter_of_aEq {A B : Set ℕ} (h : AEq A B) (hA : A ∈ hyperfilter ℕ) :
    B ∈ hyperfilter ℕ := by
  have hfin : (A \ B).Finite := h.subset (fun x hx ↦ Or.inl hx)
  exact Filter.mem_of_superset (Filter.inter_mem hA hfin.compl_mem_hyperfilter)
    (fun x ⟨hxA, hx⟩ ↦ by by_contra hxB; exact hx ⟨hxA, hxB⟩)

lemma aEq_of_eq {A B : Set ℕ} (h : A = B) : AEq A B := by simp [AEq, h]

lemma isHomMod_Fᵤ : IsHomMod Fᵤ := by
  refine ⟨fun A B h ↦ aEq_of_eq ?_, fun A B ↦ aEq_of_eq ?_, fun A ↦ aEq_of_eq ?_⟩
  · have h' : AEq B A := by simpa [AEq, symmDiff_comm] using h
    ext n
    exact ⟨mem_hyperfilter_of_aEq h, mem_hyperfilter_of_aEq h'⟩
  · ext n
    simp [Fᵤ, Ultrafilter.union_mem_iff]
  · ext n
    simp [Fᵤ, Ultrafilter.compl_mem_iff_notMem]

lemma not_induced_Fᵤ : ¬ ∃ f : ℕ → ℕ, ∀ K, AEq (f ⁻¹' K) (Fᵤ K) := by
  rintro ⟨f, hf⟩
  set R := Set.range f
  -- `R ∈ U`, hence `R` is infinite
  have hR : R ∈ hyperfilter ℕ := by
    by_contra hR
    have h := hf R
    have : Fᵤ R = ∅ := by ext n; simp [Fᵤ, hR]
    rw [this, Set.preimage_range] at h
    exact Set.infinite_univ (h.subset fun x hx ↦ Or.inl ⟨hx, fun h ↦ h⟩)
  have hRi : R.Infinite := fun hfin ↦ hfin.notMem_hyperfilter hR
  have hRi' : (Set.ofPred (· ∈ R)).Infinite := hRi
  -- split `R` into two disjoint infinite parts
  set A := Set.range (fun m ↦ Nat.nth (· ∈ R) (2 * m))
  set B := Set.range (fun m ↦ Nat.nth (· ∈ R) (2 * m + 1))
  have hinj := Nat.nth_injective hRi'
  have hAi : A.Infinite := Set.infinite_range_of_injective
    (fun a b h ↦ by have := hinj h; omega)
  have hBi : B.Infinite := Set.infinite_range_of_injective
    (fun a b h ↦ by have := hinj h; omega)
  have hAR : A ⊆ R := by rintro _ ⟨m, rfl⟩; exact Nat.nth_mem_of_infinite hRi' _
  have hBR : B ⊆ R := by rintro _ ⟨m, rfl⟩; exact Nat.nth_mem_of_infinite hRi' _
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have := hinj hb
    omega
  -- a part not in `U` has a finite preimage, but it is infinite
  have key : ∀ C ⊆ R, C.Infinite → C ∈ hyperfilter ℕ := by
    intro C hCR hCi
    by_contra hC
    have h := hf C
    have : Fᵤ C = ∅ := by ext n; simp [Fᵤ, hC]
    rw [this] at h
    have hfin : (f ⁻¹' C).Finite := h.subset fun x hx ↦ Or.inl ⟨hx, fun h ↦ h⟩
    apply hCi
    have : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset hCR
    rw [← this]
    exact hfin.image f
  have hA := key A hAR hAi
  have hB := key B hBR hBi
  have := Filter.inter_mem hA hB
  rw [hAB.inter_eq] at this
  exact Ultrafilter.empty_notMem this

/-- Scottish Book Problem 13, Laver's ultrafilter example: an endomorphism of `P(ℕ)/fin` that is
not induced by a preimage map. -/
theorem scottish_book_13.variants.preimage :
    ¬ ∀ F : Set ℕ → Set ℕ, IsHomMod F → ∃ f : ℕ → ℕ, ∀ K, AEq (f ⁻¹' K) (F K) :=
  fun H ↦ not_induced_Fᵤ (H Fᵤ isHomMod_Fᵤ)

end Laver

end Funktor.ScottishBook13
