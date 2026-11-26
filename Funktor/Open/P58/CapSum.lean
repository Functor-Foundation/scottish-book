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
import Funktor.Open.P58.Capacity

/-!
# Capacities of sums (towards Scottish Book Problem 58, part (b))

Tools for counting separated copies of a space `T` with `Homog T t` (see `Capacity.lean`):

* `Cap.of_le`, `cap_zero`: fewer copies; no copies.
* `cap_of_tops`, `cap_of_card`: copies whose top points lie in an open set can be moved into the
  open set.
* `cap_sum`: if `X ⊕ Y` contains `a + b + 1` separated copies, then `X` contains `a + 1` or `Y`
  contains `b + 1`.
* `cap_sigma_slot`: copies in a disjoint sum whose top points lie in one summand can be moved into
  that summand.
* `absorb_of_cap_two`: if `T'` contains two separated copies of `T`, then `T' ⊕ T ≼ T'` (for a
  `T₁` space `T'` with a basis of clopen sets and with `Homog T' t'`).
-/

namespace Funktor.Open.P58

open Set Filter Topology

section capsum

variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]

theorem Cap.of_le {k k' : ℕ} (h : k ≤ k') (hc : Cap T X k') : Cap T X k := by
  obtain ⟨g, hg⟩ := hc
  exact ⟨g ∘ Sigma.map (Fin.castLE h) fun _ x ↦ x,
    hg.comp ((isEmbedding_sigmaMap (σ := fun _ : Fin k ↦ T) (τ := fun _ : Fin k' ↦ T)
      (Fin.castLE_injective h)).mpr fun _ ↦ IsEmbedding.id)⟩

theorem cap_zero (T X : Type*) [TopologicalSpace T] [TopologicalSpace X] : Cap T X 0 :=
  ⟨fun p ↦ p.1.elim0, IsEmbedding.of_subsingleton _⟩

/-- Copies whose top points lie in an open set can be moved into the open set. -/
theorem cap_of_tops {t : T} (ht : Homog T t) {K r : ℕ} {g : (Σ _ : Fin K, T) → X}
    (hg : IsEmbedding g) {O : Set X} (hO : IsOpen O) (κ : Fin r → Fin K)
    (hκ : Function.Injective κ) (h : ∀ a, g ⟨κ a, t⟩ ∈ O) : Cap T O r :=
  shrink ht (g := g ∘ Sigma.map κ fun _ x ↦ x)
    (hg.comp ((isEmbedding_sigmaMap (σ := fun _ : Fin r ↦ T) (τ := fun _ : Fin K ↦ T)
      hκ).mpr fun _ ↦ IsEmbedding.id)) hO h

/-- If at least `r` of the top points lie in an open set, the open set contains `r` separated
copies. -/
theorem cap_of_card {t : T} (ht : Homog T t) {K r : ℕ} {g : (Σ _ : Fin K, T) → X}
    (hg : IsEmbedding g) {O : Set X} (hO : IsOpen O) (s : Finset (Fin K))
    (hs : ∀ k ∈ s, g ⟨k, t⟩ ∈ O) (hr : r ≤ s.card) : Cap T O r := by
  obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq hr
  exact cap_of_tops ht hg hO (u.orderEmbOfFin hcard) (u.orderEmbOfFin hcard).injective
    fun a ↦ hs _ (hu (Finset.orderEmbOfFin_mem u hcard a))

/-- Capacities are subadditive. -/
theorem cap_sum {t : T} (ht : Homog T t) {a b : ℕ} (h : Cap T (X ⊕ Y) (a + b + 1)) :
    Cap T X (a + 1) ∨ Cap T Y (b + 1) := by
  classical
  obtain ⟨g, hg⟩ := h
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (a + b + 1)))) (fun k ↦ (g ⟨k, t⟩).isLeft = true)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  by_cases hs : a + 1 ≤ (Finset.univ.filter fun k : Fin (a + b + 1) ↦
      (g ⟨k, t⟩).isLeft = true).card
  · left
    refine (cap_of_card ht hg isOpen_range_inl _ (fun k hk ↦ ?_) hs).mono
      (emb_of_range IsOpenEmbedding.inl.isEmbedding)
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (Finset.mem_filter.mp hk).2
    exact ⟨y, hy.symm⟩
  · right
    refine (cap_of_card ht hg isOpen_range_inr _ (fun k hk ↦ ?_) (by omega : b + 1 ≤
      (Finset.univ.filter fun k : Fin (a + b + 1) ↦ ¬(g ⟨k, t⟩).isLeft = true).card)).mono
      (emb_of_range IsOpenEmbedding.inr.isEmbedding)
    have hk' := (Finset.mem_filter.mp hk).2
    rw [Bool.not_eq_true, Sum.isLeft_eq_false] at hk'
    obtain ⟨y, hy⟩ := Sum.isRight_iff.mp hk'
    exact ⟨y, hy.symm⟩

/-- Copies in a disjoint sum whose top points lie in one summand can be moved into it. -/
theorem cap_sigma_slot {σ : Type*} {Z : σ → Type*} [∀ s, TopologicalSpace (Z s)] {t : T}
    (ht : Homog T t) {K r : ℕ} {g : (Σ _ : Fin K, T) → Σ s, Z s} (hg : IsEmbedding g) (s₀ : σ)
    (u : Finset (Fin K)) (hu : ∀ k ∈ u, (g ⟨k, t⟩).1 = s₀) (hr : r ≤ u.card) :
    Cap T (Z s₀) r := by
  refine (cap_of_card ht hg (isOpen_range_sigmaMk (i := s₀)) u (fun k hk ↦ ?_) hr).mono
    (emb_of_range IsEmbedding.sigmaMk)
  have key : ∀ x : (Σ s, Z s), x.1 = s₀ → x ∈ range (Sigma.mk s₀) := by
    rintro ⟨s, y⟩ rfl
    exact ⟨y, rfl⟩
  exact key _ (hu k hk)

/-- If `T'` contains two separated copies of `T`, one more copy of `T` is absorbed by `T'`. -/
theorem absorb_of_cap_two {T' : Type*} [TopologicalSpace T'] [T1Space T'] {t : T}
    (ht : Homog T t) {t' : T'} (ht' : Homog T' t')
    (hzd : ∀ (x : T') (U : Set T'), U ∈ 𝓝 x → ∃ N : Set T', IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (h : Cap T T' 2) : T' ⊕ T ≼ T' := by
  obtain ⟨g, hg⟩ := h
  -- a copy whose top is not `t'`
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, g ⟨k, t⟩ ≠ t' := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := hg.injective ((hcon 0).trans (hcon 1).symm)
    exact absurd (Sigma.mk.inj_iff.mp this).1 (by decide)
  obtain ⟨V, hVcl, hpV, hV⟩ := hzd (g ⟨k, t⟩) {t'}ᶜ (isOpen_compl_singleton.mem_nhds hk)
  have h1 : T ≼ V :=
    heavy_top ht (e := fun x ↦ g ⟨k, x⟩) (hg.comp IsEmbedding.sigmaMk) V
      (hVcl.isOpen.mem_nhds hpV)
  have h2 : T' ≼ (Vᶜ : Set T') := by
    obtain ⟨h', hh', -, hmem⟩ := ht' Vᶜ (hVcl.compl.isOpen.mem_nhds fun hc ↦ hV hc rfl)
    exact emb_set_of_forall_mem hh' _ hmem
  exact ((Emb.sum h2 h1).trans (Emb.of_homeomorph (Homeomorph.sumComm _ _))).trans
    (sum_emb_of_isClopen hVcl)

end capsum

end Funktor.Open.P58
