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
import Funktor.Open.P58.Generic

/-!
# Covering steps for flags with a general absorbing part (Scottish Book Problem 58, general `N`)

In `Generic.lean` the flag is `Flag Z₁ Z₂ = ω·Cone Z₁ ⊕ ω·Cone Z₂`. Here the first summand is
replaced by `ω·F` for a space `F` (in the applications a finite sum of cones), so that the flag can
absorb the points over several ideals at once.

What is needed from `F` is the property `LeftAbs F N`: whenever `ω·F` embeds in a sum `S ⊕ S'` and
`S'` is *small* in the sense of a predicate `N`, then `ω·F` embeds in `S`. The predicate `N` is
assumed to be closed under subspaces, finite disjoint sums and binary sums (`Closed N`); the
intended meaning of `N T` is "no countable family of copies of a component of `F` embeds in `T`".

* `LeftAbs.cone`, `LeftAbs.sum`: cones have the property, and it passes to sums.
* `mcover_cone_step`, `mcover_flag_closed`, `mcover_closed_top`: the covering steps of
  `Generic.lean` for the flag `MFlag F Z₂ = ω·F ⊕ ω·Cone Z₂`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

/-- A predicate on spaces which is closed under subspaces, finite disjoint sums and sums. -/
structure Closed (N : ∀ (T : Type u) [TopologicalSpace T], Prop) : Prop where
  mono : ∀ {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T'], T ≼ T' → N T' → N T
  sigma : ∀ {κ : Type} [Finite κ] {Y : κ → Type u} [∀ i, TopologicalSpace (Y i)],
    (∀ i, N (Y i)) → N (Σ i, Y i)
  sum : ∀ {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T'], N T → N T' → N (T ⊕ T')

/-- Countably many copies of `F`, embedded in a sum with a small right summand, embed in the left
summand. -/
def LeftAbs (F : Type u) [TopologicalSpace F] (N : ∀ (T : Type u) [TopologicalSpace T], Prop) :
    Prop :=
  ∀ (S S' : Type u) [TopologicalSpace S] [TopologicalSpace S'],
    ((Σ _ : ℕ, F) ≼ S ⊕ S') → N S' → ((Σ _ : ℕ, F) ≼ S)

section leftAbs

variable {N : ∀ (T : Type u) [TopologicalSpace T], Prop}
variable {F₁ F₂ Z : Type u} [TopologicalSpace F₁] [TopologicalSpace F₂] [TopologicalSpace Z]

/-- A cone has the property, if no small space contains countably many copies of it. -/
theorem LeftAbs.cone
    (hZ : ∀ (T : Type u) [TopologicalSpace T], N T → ¬ ((Σ _ : ℕ, Cone Z) ≼ T)) :
    LeftAbs (Cone Z) N := fun _ S' _ _ h hS' ↦
  (Cone.omega_emb_sum h).resolve_right (hZ S' hS')

/-- The property passes to sums. -/
theorem LeftAbs.sum (h₁ : LeftAbs F₁ N) (h₂ : LeftAbs F₂ N) (hN : Closed N) :
    LeftAbs (F₁ ⊕ F₂) N := by
  intro S S' _ _ h hS'
  obtain ⟨U, hU, hUS, hUc⟩ := exists_isClopen_of_emb_sum h
  let ι₁ : (Σ _ : ℕ, F₁) → Σ _ : ℕ, F₁ ⊕ F₂ := Sigma.map id fun _ x ↦ Sum.inl x
  let ι₂ : (Σ _ : ℕ, F₂) → Σ _ : ℕ, F₁ ⊕ F₂ := Sigma.map id fun _ x ↦ Sum.inr x
  have hι₁ : IsEmbedding ι₁ :=
    (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ F₁) (τ := fun _ : ℕ ↦ F₁ ⊕ F₂)
      Function.injective_id).mpr fun _ ↦ IsEmbedding.inl
  have hι₂ : IsEmbedding ι₂ :=
    (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ F₂) (τ := fun _ : ℕ ↦ F₁ ⊕ F₂)
      Function.injective_id).mpr fun _ ↦ IsEmbedding.inr
  have e₁ : (Σ _ : ℕ, F₁) ≼ (ι₁ ⁻¹' U : Set (Σ _ : ℕ, F₁)) := by
    refine h₁ _ _ (emb_sum_of_isClopen (hU.preimage hι₁.continuous)) (hN.mono ?_ hS')
    exact (emb_set_of_forall_mem (f := fun x : ((ι₁ ⁻¹' U)ᶜ : Set (Σ _ : ℕ, F₁)) ↦ ι₁ x.1)
      (hι₁.comp IsEmbedding.subtypeVal) Uᶜ fun x ↦ x.2).trans hUc
  have e₂ : (Σ _ : ℕ, F₂) ≼ (ι₂ ⁻¹' U : Set (Σ _ : ℕ, F₂)) := by
    refine h₂ _ _ (emb_sum_of_isClopen (hU.preimage hι₂.continuous)) (hN.mono ?_ hS')
    exact (emb_set_of_forall_mem (f := fun x : ((ι₂ ⁻¹' U)ᶜ : Set (Σ _ : ℕ, F₂)) ↦ ι₂ x.1)
      (hι₂.comp IsEmbedding.subtypeVal) Uᶜ fun x ↦ x.2).trans hUc
  have hG : IsEmbedding (Sum.elim (fun x : (ι₁ ⁻¹' U : Set (Σ _ : ℕ, F₁)) ↦ ι₁ x.1)
      (fun x : (ι₂ ⁻¹' U : Set (Σ _ : ℕ, F₂)) ↦ ι₂ x.1)) :=
    isEmbedding_sum_of_index _ (hι₁.comp IsEmbedding.subtypeVal)
      (hι₂.comp IsEmbedding.subtypeVal) (fun p ↦ p.2.isLeft)
      (continuous_sigma fun _ ↦ continuous_isLeft) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hUemb : (ι₁ ⁻¹' U : Set (Σ _ : ℕ, F₁)) ⊕ (ι₂ ⁻¹' U : Set (Σ _ : ℕ, F₂)) ≼ U :=
    emb_set_of_forall_mem hG U (by
      rintro (x | x)
      · exact x.2
      · exact x.2)
  exact ((sigma_nat_sum_emb.trans (Emb.sum e₁ e₂)).trans hUemb).trans hUS

end leftAbs

/-- Countably many copies of `F` and countably many copies of `Cone Z₂`. -/
abbrev MFlag (F Z₂ : Type u) [TopologicalSpace F] [TopologicalSpace Z₂] : Type u :=
  (Σ _ : ℕ, F) ⊕ (Σ _ : ℕ, Cone Z₂)

section mflag

variable {N : ∀ (T : Type u) [TopologicalSpace T], Prop}
variable {F Z₂ : Type u} [TopologicalSpace F] [TopologicalSpace Z₂]

theorem MFlag.sum_self : MFlag F Z₂ ⊕ MFlag F Z₂ ≼ MFlag F Z₂ :=
  (Emb.of_homeomorph (Homeomorph.sumSumSumComm _ _ _ _)).trans
    (Emb.sum sigma_nat_sum_self sigma_nat_sum_self)

variable {X X' P : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace P]

theorem MFlag.absorb (h : X ≼ MFlag F Z₂) (h' : X' ≼ MFlag F Z₂) : X ⊕ X' ≼ MFlag F Z₂ :=
  (Emb.sum h h').trans MFlag.sum_self

theorem MFlag.sum_absorb (h : X ≼ MFlag F Z₂) (h' : X' ≼ MFlag F Z₂ ⊕ P) :
    X ⊕ X' ≼ MFlag F Z₂ ⊕ P :=
  (Emb.sum h h').trans ((Emb.of_homeomorph (Homeomorph.sumAssoc _ _ P).symm).trans
    (Emb.sum MFlag.sum_self (Emb.refl P)))

theorem MFlag.fin_absorb (k : ℕ) : (Σ _ : Fin k, MFlag F Z₂) ≼ MFlag F Z₂ :=
  (fin_sigma_emb_nat_sigma k).trans
    (sigma_nat_sum_emb.trans (Emb.sum sigma_nat_sigma_nat sigma_nat_sigma_nat))

/-- A flag embedded in a sum embeds in the left summand, if the right summand is small and does
not contain countably many copies of `Cone Z₂`. -/
theorem MFlag.emb_left {S S' : Type u} [TopologicalSpace S] [TopologicalSpace S']
    (hF : LeftAbs F N) (hN : Closed N) (h : MFlag F Z₂ ≼ S ⊕ S') (h1 : N S')
    (h2 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ S')) : MFlag F Z₂ ≼ S := by
  obtain ⟨U, hU, hUS, hUc⟩ := exists_isClopen_of_emb_sum h
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces U
  refine ((Emb.sum ?_ ?_).trans (Emb.of_homeomorph e.symm)).trans hUS
  · have hcl : IsClopen (Sum.inl ⁻¹' U : Set (Σ _ : ℕ, F)) := hU.preimage continuous_inl
    refine hF _ _ (emb_sum_of_isClopen hcl) (hN.mono ?_ h1)
    exact (emb_set_of_forall_mem (f := fun x : ((Sum.inl ⁻¹' U)ᶜ : Set (Σ _ : ℕ, F)) ↦
      (Sum.inl x.1 : MFlag F Z₂))
      (IsOpenEmbedding.inl.isEmbedding.comp IsEmbedding.subtypeVal) Uᶜ fun x ↦ x.2).trans hUc
  · have hcl : IsClopen (Sum.inr ⁻¹' U : Set (Σ _ : ℕ, Cone Z₂)) := hU.preimage continuous_inr
    rcases Cone.omega_emb_sum (emb_sum_of_isClopen hcl) with h' | h'
    · exact h'
    · refine absurd ((h'.trans ?_).trans hUc) h2
      exact emb_set_of_forall_mem (f := fun x : ((Sum.inr ⁻¹' U)ᶜ : Set (Σ _ : ℕ, Cone Z₂)) ↦
        (Sum.inr x.1 : MFlag F Z₂))
        (IsOpenEmbedding.inr.isEmbedding.comp IsEmbedding.subtypeVal) Uᶜ fun x ↦ x.2

variable {W Y : Type u} [TopologicalSpace W] [TopologicalSpace Y]

/-- A covering step: from a point over `W` to a point over `W ⊕ Y`. -/
theorem mcover_cone_step (hF : LeftAbs F N) (hN : Closed N)
    {κ : Type} [Finite κ] {g : κ → Type u} [∀ j, TopologicalSpace (g j)]
    (hg : ∀ j, IsPrime (g j)) (hgW : ∀ j, g j ≼ W) (hWg : FinEmb W (Σ j, g j))
    (hd : ∀ T : Set (W ⊕ Y), (Y ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, W)
    (hA : (Σ _ : ℕ, W ⊕ Y) ≼ MFlag F Z₂)
    (hn₁ : ¬ (Cone W ≼ MFlag F Z₂)) (hn₂ : ¬ (Cone W ≼ W ⊕ Y))
    (hn₃ : N (W ⊕ Y)) (hn₄ : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ W ⊕ Y))
    (S : Set (MFlag F Z₂ ⊕ Cone (W ⊕ Y))) (hS : MFlag F Z₂ ⊕ Cone W ≼ S) :
    (S ≼ MFlag F Z₂ ⊕ Cone W) ∨ (MFlag F Z₂ ⊕ Cone (W ⊕ Y) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) ≼ MFlag F Z₂ ⊕ Cone W) →
      S ≼ MFlag F Z₂ ⊕ Cone W := fun h ↦
    (Emb.of_homeomorph e).trans (MFlag.sum_absorb (emb_subtype _) h)
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y)))
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    by_cases hf : ∃ᶠ n in atTop, Y ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n
    · obtain ⟨φ, hφ⟩ := (hS.trans (Emb.of_homeomorph e)).trans
        (Emb.sum (Emb.refl _) (Emb.of_homeomorph e'))
      have hnA : ¬ (Cone W ≼ (Sum.inl ⁻¹' S : Set (MFlag F Z₂))) := fun h ↦
        hn₁ (h.trans (emb_subtype _))
      have hnB : ∀ n, ¬ (Cone W ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n) :=
        fun n h ↦ hn₂ (h.trans (emb_subtype _))
      have hφtop : φ (.inr SCone.top) = .inr SCone.top :=
        Cone.top_of_emb_sum_scone (f := fun c ↦ φ (.inr c))
          (hφ.comp IsOpenEmbedding.inr.isEmbedding) hnA hnB
      obtain ⟨K, hK⟩ := emb_away_of_top hφ hφtop
      have hA' : MFlag F Z₂ ≼ (Sum.inl ⁻¹' S : Set (MFlag F Z₂)) := by
        refine MFlag.emb_left hF hN hK
          (hN.sigma fun i ↦ hN.mono (emb_subtype _) hn₃) (fun h ↦ ?_)
        obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma h
        exact hn₄ (hi.trans (emb_subtype _))
      have hW : Cone W ≼ SCone fun n ↦
          SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n := by
        rcases Cone.emb_sum (emb_inr.trans (⟨φ, hφ⟩ : Emb _ _)) with h | h
        · exact absurd h hnA
        · exact h
      have hall : ∀ s, ∃ᶠ n in atTop,
          extend g Y s ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n := by
        rintro (j | _)
        · refine frequently_atTop.mpr fun N' ↦ ?_
          obtain ⟨K', hK'⟩ := Cone.emb_far hW hnB N'
          obtain ⟨i, hi⟩ := hg j _ _ ((hgW j).trans hK')
          exact ⟨i + N', Nat.le_add_left N' i, hi⟩
        · exact hf
      have hWY : FinEmb (W ⊕ Y) (Σ s, extend g Y s) :=
        FinEmb.sum (hWg.mono_right ⟨Sigma.map Sum.inl fun _ x ↦ x,
          (isEmbedding_sigmaMap (σ := g) (τ := extend g Y) Sum.inl_injective).mpr
            fun _ ↦ IsEmbedding.id⟩)
          (FinEmb.of_emb ⟨fun y ↦ ⟨.inr PUnit.unit, y⟩,
            IsEmbedding.sigmaMk (σ := extend g Y) (i := .inr PUnit.unit)⟩)
      obtain ⟨K₀, hK₀⟩ := hWY
      have hup : Cone (W ⊕ Y) ≼ (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) :=
        ((SCone.emb_cone_of_blocks (X := fun _ ↦ W ⊕ Y) (fun _ ↦ K₀) fun _ ↦ hK₀).trans
          (SCone.cone_sigma_emb_of_frequently hall)).trans (Emb.of_homeomorph e'.symm)
      exact .inr ((Emb.sum hA' hup).trans (Emb.of_homeomorph e.symm))
    · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n)
        (V := W ⊕ Y) (W := W) (fun n ↦ emb_subtype _) (by
          filter_upwards [not_frequently.mp hf] with n hn
          exact (hd _).resolve_left hn)
      exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans
        (Emb.sum ((fin_sigma_emb_nat_sigma J).trans hA) (Emb.refl _))))
  · exact .inl (hsmall (((SCone.emb_sigma_of_top_notMem _ htop).trans hA).trans emb_inl))

variable {M : Type u} [TopologicalSpace M]

/-- The short chain, first step: nothing lies strictly between the flag and the flag in which the
copies of `Cone Z₂` are replaced by a point over `Cone Z₂`. Here `M` bounds the proper subspaces of
`Cone Z₂`. -/
theorem mcover_flag_closed (hF : LeftAbs F N) (hN : Closed N)
    (hdP : ∀ T : Set (Cone Z₂), (Cone Z₂ ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, M)
    (h1 : N (Cone (Cone Z₂)))
    (h2 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Σ _ : ℕ, F))
    (h3 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone Z₂))
    (h4 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone M))
    (S : Set ((Σ _ : ℕ, F) ⊕ Cone (Cone Z₂))) (hS : MFlag F Z₂ ≼ S) :
    (S ≼ MFlag F Z₂) ∨ ((Σ _ : ℕ, F) ⊕ Cone (Cone Z₂) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set (Cone (Cone Z₂)))
  · rcases Cone.subset_dichotomy (V := Cone Z₂) (Z := Cone Z₂) (W := M) _ htop hdP with
      hH | ⟨J, hJ⟩
    · have h := hF _ _ ((emb_inl.trans hS).trans (Emb.of_homeomorph e))
        (hN.mono (emb_subtype _) h1)
      exact .inr ((Emb.sum h hH).trans (Emb.of_homeomorph e.symm))
    · exfalso
      rcases Cone.omega_emb_sum ((emb_inr.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact h2 (h.trans (emb_subtype _))
      · rcases Cone.omega_emb_sum (h.trans hJ) with h | h
        · exact h3 (Cone.omega_emb_finite_sigma h).choose_spec
        · exact h4 h
  · exact .inl ((Emb.of_homeomorph e).trans
      (Emb.sum (emb_subtype _) (SCone.emb_sigma_of_top_notMem _ htop)))

/-- The short chain, second step: nothing lies strictly between the flag with the point over
`Cone Z₂` instead of the copies of `Cone Z₂`, and the flag together with that point. -/
theorem mcover_closed_top (hF : LeftAbs F N) (hN : Closed N)
    (hdP : ∀ T : Set (Cone Z₂), (Cone Z₂ ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, M)
    (h1 : N (Cone (Cone Z₂)))
    (h5 : N (Σ _ : ℕ, Cone Z₂))
    (h6 : ¬ (Cone (Cone Z₂) ≼ MFlag F Z₂))
    (h7 : (Σ _ : ℕ, M) ≼ Σ _ : ℕ, F)
    (S : Set (MFlag F Z₂ ⊕ Cone (Cone Z₂)))
    (hS : (Σ _ : ℕ, F) ⊕ Cone (Cone Z₂) ≼ S) :
    (S ≼ (Σ _ : ℕ, F) ⊕ Cone (Cone Z₂)) ∨ (MFlag F Z₂ ⊕ Cone (Cone Z₂) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  obtain ⟨e₂⟩ := nonempty_homeomorph_sum_traces (Sum.inl ⁻¹' S : Set (MFlag F Z₂))
  have hd' : ∀ T : Set (Cone Z₂), (Cone Z₂ ≼ T) ∨ (T ≼ Σ _ : ℕ, M) := fun T ↦
    (hdP T).imp id fun ⟨k, hk⟩ ↦ hk.trans (fin_sigma_emb_nat_sigma k)
  rcases sigma_subset_dichotomy (V := Cone Z₂) (Z := Cone Z₂) (W := Σ _ : ℕ, M)
    (Sum.inr ⁻¹' (Sum.inl ⁻¹' S : Set (MFlag F Z₂))) hd' with h3 | ⟨J, h3⟩
  · have hS' := ((hS.trans (Emb.of_homeomorph e)).trans
      (Emb.sum (Emb.of_homeomorph e₂) (Emb.refl _))).trans
      (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _))
    have hQ : (Σ _ : ℕ, F) ≼
        (Sum.inl ⁻¹' (Sum.inl ⁻¹' S : Set (MFlag F Z₂)) : Set (Σ _ : ℕ, F)) :=
      hF _ _ (emb_inl.trans hS')
        (hN.sum (hN.mono (emb_subtype _) h5) (hN.mono (emb_subtype _) h1))
    have hH : Cone (Cone Z₂) ≼ (Sum.inr ⁻¹' S : Set (Cone (Cone Z₂))) := by
      rcases Cone.emb_sum ((emb_inr.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact absurd (h.trans (emb_subtype _)) h6
      · exact h
    exact .inr ((Emb.sum ((Emb.sum hQ h3).trans (Emb.of_homeomorph e₂.symm)) hH).trans
      (Emb.of_homeomorph e.symm))
  · have hM : (Σ _ : ℕ, Σ _ : ℕ, M) ≼ Σ _ : ℕ, F :=
      (Emb.sigma fun _ ↦ h7).trans sigma_nat_sigma_nat
    refine .inl ((Emb.of_homeomorph e).trans ((Emb.sum ((Emb.of_homeomorph e₂).trans
      (Emb.sum (emb_subtype _) (h3.trans (Emb.sum (Emb.refl _) hM)))) (emb_subtype _)).trans ?_))
    have hx : (Σ _ : ℕ, F) ⊕ ((Σ _ : Fin J, Cone Z₂) ⊕ (Σ _ : ℕ, F)) ≼
        (Σ _ : ℕ, F) ⊕ (Σ _ : Fin J, Cone Z₂) :=
      ((Emb.sum (Emb.refl _) (Emb.of_homeomorph (Homeomorph.sumComm _ _))).trans
        (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _).symm)).trans
        (Emb.sum sigma_nat_sum_self (Emb.refl _))
    exact ((Emb.sum hx (Emb.refl _)).trans (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _))).trans
      (Emb.sum (Emb.refl _) (SCone.sum_emb (X := fun _ ↦ Cone Z₂) J))

end mflag

end Funktor.Open.P58
