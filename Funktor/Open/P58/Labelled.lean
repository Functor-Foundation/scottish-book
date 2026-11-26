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
import Funktor.Open.P58.NormalForm
import Funktor.Open.P58.Struct

/-!
# Labelled sums and normal forms (towards Scottish Book Problem 58, part (b))

For a family of spaces `P i` (`i : ι`), a *labelled sum* is a disjoint sum `Σ q : Q, P (π q)` over
a countable index type `Q` with labels `π : Q → ι`. A space is *in normal form up to equivalence*
(`IsNF P T`) if it is mutually embeddable with a labelled sum.

* `IsNF.sum`, `IsNF.sigma`: closure under sums and countable disjoint sums.
* `IsNF.map`: change of the family.
* `IsNF.exists_nf`: a space with `IsNF P T` is mutually embeddable with a normal form `NF P β` of
  `NormalForm.lean` (the multiplicity `β i` is the number of indices with label `i`).
* `isNF_nf`: conversely, `NF P β` is a labelled sum.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section reindex

/-- A surjective embedding has an inverse embedding. -/
theorem emb_symm_of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) (hs : Function.Surjective f) : Y ≼ X :=
  Emb.of_homeomorph (hf.toHomeomorphOfSurjective hs).symm

/-- Unflattening a disjoint sum over a dependent pair (converse of `sigma_sigma_emb`). -/
theorem sigma_sigma_emb' {α : Type*} {β : α → Type*} {X : ∀ a, β a → Type*}
    [∀ a b, TopologicalSpace (X a b)] :
    (Σ p : (Σ a, β a), X p.1 p.2) ≼ Σ a, Σ b : β a, X a b := by
  refine ⟨fun r ↦ ⟨r.1.1, ⟨r.1.2, r.2⟩⟩, IsEmbedding.of_leftInverse
    (f := fun q : (Σ a, Σ b : β a, X a b) ↦
      (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ p : (Σ a, β a), X p.1 p.2))
    (fun r ↦ rfl) ?_ ?_⟩
  · refine continuous_sigma fun a ↦ continuous_sigma fun b ↦ ?_
    exact continuous_sigmaMk (σ := fun p : (Σ a, β a) ↦ X p.1 p.2) (i := ⟨a, b⟩)
  · refine continuous_sigma fun p ↦ ?_
    exact (continuous_sigmaMk (σ := fun a ↦ Σ b : β a, X a b) (i := p.1)).comp
      (continuous_sigmaMk (σ := fun b ↦ X p.1 b) (i := p.2))

/-- A disjoint sum over a sum of index types splits (converse of `sum_sigma_emb`). -/
theorem sum_sigma_emb' {α β : Type*} {F : α ⊕ β → Type*} [∀ s, TopologicalSpace (F s)] :
    (Σ s, F s) ≼ (Σ a, F (.inl a)) ⊕ (Σ b, F (.inr b)) := by
  refine ⟨fun r ↦ (match r with
      | ⟨.inl a, x⟩ => .inl ⟨a, x⟩
      | ⟨.inr b, y⟩ => .inr ⟨b, y⟩ : (Σ a, F (.inl a)) ⊕ (Σ b, F (.inr b))),
    IsEmbedding.of_leftInverse
      (f := Sum.elim (fun p ↦ (⟨.inl p.1, p.2⟩ : Σ s, F s)) (fun p ↦ ⟨.inr p.1, p.2⟩))
      ?_ ?_ ?_⟩
  · rintro ⟨a | b, x⟩ <;> rfl
  · exact Continuous.sumElim
      (continuous_sigma fun a ↦ continuous_sigmaMk (σ := F) (i := .inl a))
      (continuous_sigma fun b ↦ continuous_sigmaMk (σ := F) (i := .inr b))
  · refine continuous_sigma fun s ↦ ?_
    cases s with
    | inl a => exact continuous_inl.comp (continuous_sigmaMk (σ := fun a ↦ F (.inl a)) (i := a))
    | inr b => exact continuous_inr.comp (continuous_sigmaMk (σ := fun b ↦ F (.inr b)) (i := b))

end reindex

section isnf

variable {ι : Type} (P : ι → Type u) [∀ i, TopologicalSpace (P i)]

/-- The labelled sum: the disjoint sum of the spaces `P (π q)` over `q : Q`. -/
abbrev LSum {Q : Type} (π : Q → ι) : Type u := Σ q : Q, P (π q)

/-- `T` is mutually embeddable with a countable labelled sum of members of the family `P`. -/
def IsNF (T : Type u) [TopologicalSpace T] : Prop :=
  ∃ (Q : Type) (_ : Countable Q) (π : Q → ι), (T ≼ LSum P π) ∧ (LSum P π ≼ T)

variable {P} {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T']

theorem IsNF.congr (h : IsNF P T) (h₁ : T ≼ T') (h₂ : T' ≼ T) : IsNF P T' := by
  obtain ⟨Q, hQ, π, e₁, e₂⟩ := h
  exact ⟨Q, hQ, π, h₂.trans e₁, e₂.trans h₁⟩

theorem IsNF.of_isEmpty [IsEmpty T] : IsNF P T :=
  ⟨PEmpty, inferInstance, fun q ↦ q.elim, ⟨fun t ↦ isEmptyElim t, IsEmbedding.of_subsingleton _⟩,
    ⟨fun x ↦ x.1.elim, IsEmbedding.of_subsingleton _⟩⟩

/-- A member of the family is in normal form. -/
theorem IsNF.prime (i : ι) : IsNF P (P i) := by
  have he : IsEmbedding (@Sigma.mk PUnit.{1} (fun _ ↦ P i) PUnit.unit) := IsEmbedding.sigmaMk
  refine ⟨PUnit, inferInstance, fun _ ↦ i, ⟨_, he⟩, emb_symm_of_surjective he ?_⟩
  rintro ⟨⟨⟩, x⟩
  exact ⟨x, rfl⟩

theorem IsNF.sum (h : IsNF P T) (h' : IsNF P T') : IsNF P (T ⊕ T') := by
  obtain ⟨Q, hQ, π, e₁, e₂⟩ := h
  obtain ⟨Q', hQ', π', e₁', e₂'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim π π',
    (Emb.sum e₁ e₁').trans (sum_sigma_emb (F := fun s : Q ⊕ Q' ↦ P (Sum.elim π π' s))),
    (sum_sigma_emb' (F := fun s : Q ⊕ Q' ↦ P (Sum.elim π π' s))).trans (Emb.sum e₂ e₂')⟩

/-- A countable disjoint sum of spaces in normal form is in normal form. -/
theorem IsNF.sigma {κ : Type} [Countable κ] {B : κ → Type u} [∀ k, TopologicalSpace (B k)]
    (h : ∀ k, IsNF P (B k)) : IsNF P (Σ k, B k) := by
  choose Q hQ π e₁ e₂ using h
  exact ⟨Σ k, Q k, inferInstance, fun p ↦ π p.1 p.2,
    (Emb.sigma' e₁).trans (sigma_sigma_emb (X := fun k q ↦ P (π k q))),
    (sigma_sigma_emb' (X := fun k q ↦ P (π k q))).trans (Emb.sigma' e₂)⟩

/-- Change of the family along a map of indices that preserves the spaces up to equivalence. -/
theorem IsNF.map {ι' : Type} {P' : ι' → Type u} [∀ i, TopologicalSpace (P' i)] (f : ι → ι')
    (hf : ∀ i, (P i ≼ P' (f i)) ∧ (P' (f i) ≼ P i)) (h : IsNF P T) : IsNF P' T := by
  obtain ⟨Q, hQ, π, e₁, e₂⟩ := h
  exact ⟨Q, hQ, f ∘ π, e₁.trans (Emb.sigma' fun q ↦ (hf (π q)).1),
    (Emb.sigma' fun q ↦ (hf (π q)).2).trans e₂⟩

/-- The normal form `NF P β` is a labelled sum. -/
theorem isNF_nf [Countable ι] (β : ι → Option ℕ) : IsNF P (NF P β) :=
  ⟨{p : ι × ℕ // okSlot β p}, inferInstance, fun p ↦ p.1.1, Emb.refl _, Emb.refl _⟩

/-- A space in normal form up to equivalence is mutually embeddable with some `NF P β`. -/
theorem IsNF.exists_nf (h : IsNF P T) :
    ∃ β : ι → Option ℕ, (T ≼ NF P β) ∧ (NF P β ≼ T) := by
  classical
  obtain ⟨Q, hQ, π, e₁, e₂⟩ := h
  let β : ι → Option ℕ := fun i ↦
    if Finite {q // π q = i} then some (Nat.card {q // π q = i}) else none
  have hε : ∀ i, Nonempty ({q // π q = i} ≃ {s : ℕ // ∀ n, β i = some n → s < n}) := by
    intro i
    by_cases hfin : Finite {q // π q = i}
    · have hβ : β i = some (Nat.card {q // π q = i}) := if_pos hfin
      refine ⟨(Finite.equivFin _).trans
        (Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun s ↦ ?_))⟩
      rw [hβ]
      exact ⟨fun hs n hn ↦ Option.some.inj hn ▸ hs, fun hs ↦ hs _ rfl⟩
    · have hβ : β i = none := if_neg hfin
      have : Infinite {q // π q = i} := not_finite_iff_infinite.mp hfin
      obtain ⟨e⟩ := nonempty_equiv_of_countable (α := {q // π q = i}) (β := ℕ)
      refine ⟨e.trans (Equiv.subtypeUnivEquiv fun s n hn ↦ ?_).symm⟩
      rw [hβ] at hn
      cases hn
  have ε : ∀ i, {q // π q = i} ≃ {s : ℕ // ∀ n, β i = some n → s < n} := fun i ↦ (hε i).some
  let Φ : Q → {p : ι × ℕ // okSlot β p} := fun q ↦
    ⟨(π q, (ε (π q) ⟨q, rfl⟩).1), (ε (π q) ⟨q, rfl⟩).2⟩
  have hΦ : ∀ i (a : {q // π q = i}), Φ a.1 = ⟨(i, (ε i a).1), (ε i a).2⟩ := by
    rintro i ⟨q, rfl⟩
    rfl
  have hinj : Function.Injective Φ := by
    intro q q' hqq
    have key : ∀ i (a : {q // π q = i}) j (b : {q // π q = j}), i = j →
        (ε i a).1 = (ε j b).1 → a.1 = b.1 := by
      rintro i a j b rfl hab
      exact congrArg Subtype.val ((ε i).injective (Subtype.ext hab))
    have h1 : (Φ q).1.1 = (Φ q').1.1 :=
      congrArg (fun p : {p : ι × ℕ // okSlot β p} ↦ p.1.1) hqq
    have h2 : (Φ q).1.2 = (Φ q').1.2 :=
      congrArg (fun p : {p : ι × ℕ // okSlot β p} ↦ p.1.2) hqq
    exact key _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h1 h2
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨i, s⟩, hs⟩
    refine ⟨((ε i).symm ⟨s, hs⟩).1, ?_⟩
    rw [hΦ i ((ε i).symm ⟨s, hs⟩)]
    exact Subtype.ext (by simp)
  have he : IsEmbedding (Sigma.map Φ (fun _ y ↦ y) : LSum P π → NF P β) :=
    (isEmbedding_sigmaMap (f₁ := Φ) (σ := fun q ↦ P (π q)) (τ := fun p ↦ P p.1.1) hinj).mpr
      fun _ ↦ IsEmbedding.id
  have hs : Function.Surjective (Sigma.map Φ (fun _ y ↦ y) : LSum P π → NF P β) := by
    rintro ⟨p, y⟩
    obtain ⟨q, rfl⟩ := hsurj p
    exact ⟨⟨q, y⟩, rfl⟩
  exact ⟨β, e₁.trans ⟨_, he⟩, (emb_symm_of_surjective he hs).trans e₂⟩

end isnf

end Funktor.Open.P58
