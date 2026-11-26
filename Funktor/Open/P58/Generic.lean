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
import Funktor.Open.P58.Struct

/-!
# The general covering steps (towards Scottish Book Problem 58, general `N`)

Let `Flag Z₁ Z₂` be the sum of countably many copies of `Cone Z₁` and of `Cone Z₂`.

* `cover_first_step`: nothing lies strictly between `Flag Z₁ Z₂` and
  `Flag Z₁ Z₂ ⊕ Cone (Z₁ ⊕ Z₂)`, if every subspace of `Z₁ ⊕ Z₂` without a copy of one of the two
  summands embeds in finitely many copies of the other one.
* `cover_cone_step`: nothing lies strictly between `Flag Z₁ Z₂ ⊕ Cone W` and
  `Flag Z₁ Z₂ ⊕ Cone (W ⊕ Y)`, if `W` is a finite sum of prime spaces and every subspace of `W ⊕ Y`
  without a copy of `Y` embeds in finitely many copies of `W`.
* `cover_flag_closed`, `cover_closed_top`: the two steps of the short chain
  `Flag Z₁ Z₂ ≼ (Σ Cone Z₁) ⊕ Cone (Cone Z₂) ≼ Flag Z₁ Z₂ ⊕ Cone (Cone Z₂)`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

/-- `X` embeds in finitely many copies of `Y`. -/
def FinEmb (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ k, X ≼ Σ _ : Fin k, Y

section finemb

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem FinEmb.of_emb (h : X ≼ Y) : FinEmb X Y := ⟨1, h.trans emb_fin_one⟩

theorem FinEmb.sum (h₁ : FinEmb X Z) (h₂ : FinEmb Y Z) : FinEmb (X ⊕ Y) Z := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, sum_emb_fin_sigma ha hb⟩

theorem FinEmb.emb_trans (h : X ≼ Y) (h' : FinEmb Y Z) : FinEmb X Z := by
  obtain ⟨k, hk⟩ := h'
  exact ⟨k, h.trans hk⟩

theorem FinEmb.mono_right (h : FinEmb X Y) (h' : Y ≼ Z) : FinEmb X Z := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans (Emb.sigma' fun _ ↦ h')⟩

theorem FinEmb.trans (h : FinEmb X Y) (h' : FinEmb Y Z) : FinEmb X Z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  have h1 : (Σ _ : Fin k, Σ _ : Fin l, Z) ≼ Σ _ : (Σ _ : Fin k, Fin l), Z :=
    sigma_sigma_emb (X := fun (_ : Fin k) (_ : Fin l) ↦ Z)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ _ : Fin k, Fin l)
  exact ⟨n, ((hk.trans (Emb.sigma' fun _ ↦ hl)).trans h1).trans
    ⟨Sigma.map e fun _ z ↦ z, (isEmbedding_sigmaMap (σ := fun _ : (Σ _ : Fin k, Fin l) ↦ Z)
      (τ := fun _ : Fin n ↦ Z) e.injective).mpr fun _ ↦ IsEmbedding.id⟩⟩

end finemb

/-- A space is prime if, whenever it embeds in a finite disjoint sum, it embeds in a summand. -/
def IsPrime (g : Type u) [TopologicalSpace g] : Prop :=
  ∀ (κ : Type) [Finite κ] (X : κ → Type u) [∀ i, TopologicalSpace (X i)],
    (g ≼ Σ i, X i) → ∃ i, g ≼ X i

theorem Cone.isPrime {Z : Type u} [TopologicalSpace Z] : IsPrime (Cone Z) :=
  fun _ _ _ _ h ↦ Cone.emb_sigma h

theorem Cone.omega_isPrime {Z : Type u} [TopologicalSpace Z] : IsPrime (Σ _ : ℕ, Cone Z) :=
  fun _ _ _ _ h ↦ Cone.omega_emb_finite_sigma h

/-- A cone embedded in a cone over blocks, but in no single block, has its blocks embedded in
finite sums of arbitrarily far blocks. -/
theorem Cone.emb_far {Z : Type u} [TopologicalSpace Z] {Y : ℕ → Type u}
    [∀ n, TopologicalSpace (Y n)] (h : Cone Z ≼ SCone Y) (hn : ∀ n, ¬ (Cone Z ≼ Y n)) (N : ℕ) :
    ∃ K, Z ≼ Σ n : Fin K, Y (n + N) := by
  rcases Cone.emb_sum (h.trans (SCone.emb_split N)) with h1 | h1
  · obtain ⟨i, hi⟩ := Cone.emb_sigma h1
    exact absurd hi (hn i)
  · rcases Cone.emb_scone h1 with ⟨n, h2⟩ | h2
    · exact absurd h2 (hn (n + N))
    · exact h2

/-- A finite family extended by one more space. -/
def extend {κ : Type} (g : κ → Type u) (Y : Type u) : κ ⊕ PUnit.{1} → Type u
  | .inl j => g j
  | .inr _ => Y

instance {κ : Type} {g : κ → Type u} [∀ j, TopologicalSpace (g j)] {Y : Type u}
    [TopologicalSpace Y] : ∀ s, TopologicalSpace (extend g Y s)
  | .inl j => inferInstanceAs (TopologicalSpace (g j))
  | .inr _ => inferInstanceAs (TopologicalSpace Y)

/-- Countably many copies of `Cone Z₁` and countably many copies of `Cone Z₂`. -/
abbrev Flag (Z₁ Z₂ : Type u) [TopologicalSpace Z₁] [TopologicalSpace Z₂] : Type u :=
  (Σ _ : ℕ, Cone Z₁) ⊕ (Σ _ : ℕ, Cone Z₂)

section flag

variable {Z₁ Z₂ : Type u} [TopologicalSpace Z₁] [TopologicalSpace Z₂]

theorem Flag.sum_self : Flag Z₁ Z₂ ⊕ Flag Z₁ Z₂ ≼ Flag Z₁ Z₂ :=
  (Emb.of_homeomorph (Homeomorph.sumSumSumComm _ _ _ _)).trans
    (Emb.sum sigma_nat_sum_self sigma_nat_sum_self)

variable {X X' P : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace P]

theorem Flag.absorb (h : X ≼ Flag Z₁ Z₂) (h' : X' ≼ Flag Z₁ Z₂) : X ⊕ X' ≼ Flag Z₁ Z₂ :=
  (Emb.sum h h').trans Flag.sum_self

theorem Flag.sum_absorb (h : X ≼ Flag Z₁ Z₂) (h' : X' ≼ Flag Z₁ Z₂ ⊕ P) :
    X ⊕ X' ≼ Flag Z₁ Z₂ ⊕ P :=
  (Emb.sum h h').trans ((Emb.of_homeomorph (Homeomorph.sumAssoc _ _ P).symm).trans
    (Emb.sum Flag.sum_self (Emb.refl P)))

theorem Flag.cone_left : Cone Z₁ ≼ Flag Z₁ Z₂ := emb_sigma_nat_self.trans emb_inl

theorem Flag.cone_right : Cone Z₂ ≼ Flag Z₁ Z₂ := emb_sigma_nat_self.trans emb_inr

theorem Flag.omega_blocks : (Σ _ : ℕ, Z₁ ⊕ Z₂) ≼ Flag Z₁ Z₂ :=
  sigma_nat_sum_emb.trans (Emb.sum
    (Emb.sigma fun _ ↦ emb_sigma_nat_self.trans (emb_sigma_scone (X := fun _ ↦ Z₁)))
    (Emb.sigma fun _ ↦ emb_sigma_nat_self.trans (emb_sigma_scone (X := fun _ ↦ Z₂))))

/-- The first covering step: from the flag to the flag with a point over `Z₁ ⊕ Z₂`. -/
theorem cover_first_step
    (hd₁ : ∀ T : Set (Z₁ ⊕ Z₂), (Z₁ ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, Z₂)
    (hd₂ : ∀ T : Set (Z₁ ⊕ Z₂), (Z₂ ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, Z₁)
    (hn₁ : ¬ ((Σ _ : ℕ, Cone Z₁) ≼ Cone (Z₁ ⊕ Z₂)))
    (hn₂ : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone (Z₁ ⊕ Z₂)))
    (S : Set (Flag Z₁ Z₂ ⊕ Cone (Z₁ ⊕ Z₂))) (hS : Flag Z₁ Z₂ ≼ S) :
    (S ≼ Flag Z₁ Z₂) ∨ (Flag Z₁ Z₂ ⊕ Cone (Z₁ ⊕ Z₂) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂))) ≼ Flag Z₁ Z₂) → S ≼ Flag Z₁ Z₂ :=
    fun h ↦ (Emb.of_homeomorph e).trans (Flag.absorb (emb_subtype _) h)
  have hfin : ∀ J : ℕ, (Σ _ : Fin J, Z₁ ⊕ Z₂) ≼ Flag Z₁ Z₂ := fun J ↦
    (fin_sigma_emb_nat_sigma J).trans Flag.omega_blocks
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂)))
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    by_cases h1 : ∃ᶠ n in atTop, Z₁ ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂))) n
    · by_cases h2 : ∃ᶠ n in atTop,
          Z₂ ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂))) n
      · have hC : Cone (Z₁ ⊕ Z₂) ≼ (Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂))) :=
          (SCone.cone_sum_emb_of_frequently h1 h2).trans (Emb.of_homeomorph e'.symm)
        have hA : Flag Z₁ Z₂ ≼ (Sum.inl ⁻¹' S : Set (Flag Z₁ Z₂)) :=
          omega_sum_emb_left (hS.trans (Emb.of_homeomorph e))
            (fun h ↦ hn₁ (h.trans (emb_subtype _))) (fun h ↦ hn₂ (h.trans (emb_subtype _)))
        exact .inr ((Emb.sum hA hC).trans (Emb.of_homeomorph e.symm))
      · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
          (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂))) n)
          (V := Z₁ ⊕ Z₂) (W := Z₁) (fun n ↦ emb_subtype _) (by
            filter_upwards [not_frequently.mp h2] with n hn
            exact (hd₂ _).resolve_left hn)
        exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans
          (Flag.absorb (hfin J) Flag.cone_left)))
    · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (Z₁ ⊕ Z₂))) n)
        (V := Z₁ ⊕ Z₂) (W := Z₂) (fun n ↦ emb_subtype _) (by
          filter_upwards [not_frequently.mp h1] with n hn
          exact (hd₁ _).resolve_left hn)
      exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans
        (Flag.absorb (hfin J) Flag.cone_right)))
  · exact .inl (hsmall ((SCone.emb_sigma_of_top_notMem _ htop).trans Flag.omega_blocks))

variable {W Y : Type u} [TopologicalSpace W] [TopologicalSpace Y]

/-- A later covering step: from a point over `W` to a point over `W ⊕ Y`. -/
theorem cover_cone_step {κ : Type} [Finite κ] {g : κ → Type u} [∀ j, TopologicalSpace (g j)]
    (hg : ∀ j, IsPrime (g j)) (hgW : ∀ j, g j ≼ W) (hWg : FinEmb W (Σ j, g j))
    (hd : ∀ T : Set (W ⊕ Y), (Y ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, W)
    (hA : (Σ _ : ℕ, W ⊕ Y) ≼ Flag Z₁ Z₂)
    (hn₁ : ¬ (Cone W ≼ Flag Z₁ Z₂)) (hn₂ : ¬ (Cone W ≼ W ⊕ Y))
    (hn₃ : ¬ ((Σ _ : ℕ, Cone Z₁) ≼ W ⊕ Y)) (hn₄ : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ W ⊕ Y))
    (S : Set (Flag Z₁ Z₂ ⊕ Cone (W ⊕ Y))) (hS : Flag Z₁ Z₂ ⊕ Cone W ≼ S) :
    (S ≼ Flag Z₁ Z₂ ⊕ Cone W) ∨ (Flag Z₁ Z₂ ⊕ Cone (W ⊕ Y) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) ≼ Flag Z₁ Z₂ ⊕ Cone W) →
      S ≼ Flag Z₁ Z₂ ⊕ Cone W := fun h ↦
    (Emb.of_homeomorph e).trans (Flag.sum_absorb (emb_subtype _) h)
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y)))
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    by_cases hf : ∃ᶠ n in atTop, Y ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n
    · obtain ⟨φ, hφ⟩ := (hS.trans (Emb.of_homeomorph e)).trans
        (Emb.sum (Emb.refl _) (Emb.of_homeomorph e'))
      have hnA : ¬ (Cone W ≼ (Sum.inl ⁻¹' S : Set (Flag Z₁ Z₂))) := fun h ↦
        hn₁ (h.trans (emb_subtype _))
      have hnB : ∀ n, ¬ (Cone W ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n) :=
        fun n h ↦ hn₂ (h.trans (emb_subtype _))
      have hφtop : φ (.inr SCone.top) = .inr SCone.top :=
        Cone.top_of_emb_sum_scone (f := fun c ↦ φ (.inr c))
          (hφ.comp IsOpenEmbedding.inr.isEmbedding) hnA hnB
      obtain ⟨K, hK⟩ := emb_away_of_top hφ hφtop
      have hA' : Flag Z₁ Z₂ ≼ (Sum.inl ⁻¹' S : Set (Flag Z₁ Z₂)) := by
        refine omega_sum_emb_left hK (fun h ↦ ?_) (fun h ↦ ?_)
        · obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma h
          exact hn₃ (hi.trans (emb_subtype _))
        · obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma h
          exact hn₄ (hi.trans (emb_subtype _))
      have hW : Cone W ≼ SCone fun n ↦
          SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n := by
        rcases Cone.emb_sum (emb_inr.trans (⟨φ, hφ⟩ : Emb _ _)) with h | h
        · exact absurd h hnA
        · exact h
      have hall : ∀ s, ∃ᶠ n in atTop,
          extend g Y s ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone (W ⊕ Y))) n := by
        rintro (j | _)
        · refine frequently_atTop.mpr fun N ↦ ?_
          obtain ⟨K', hK'⟩ := Cone.emb_far hW hnB N
          obtain ⟨i, hi⟩ := hg j _ _ ((hgW j).trans hK')
          exact ⟨i + N, Nat.le_add_left N i, hi⟩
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
theorem cover_flag_closed
    (hdP : ∀ T : Set (Cone Z₂), (Cone Z₂ ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, M)
    (h1 : ¬ ((Σ _ : ℕ, Cone Z₁) ≼ Cone (Cone Z₂)))
    (h2 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Σ _ : ℕ, Cone Z₁))
    (h3 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone Z₂))
    (h4 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone M))
    (S : Set ((Σ _ : ℕ, Cone Z₁) ⊕ Cone (Cone Z₂))) (hS : Flag Z₁ Z₂ ≼ S) :
    (S ≼ Flag Z₁ Z₂) ∨ ((Σ _ : ℕ, Cone Z₁) ⊕ Cone (Cone Z₂) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set (Cone (Cone Z₂)))
  · rcases Cone.subset_dichotomy (V := Cone Z₂) (Z := Cone Z₂) (W := M) _ htop hdP with
      hH | ⟨J, hJ⟩
    · rcases Cone.omega_emb_sum ((emb_inl.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact .inr ((Emb.sum h hH).trans (Emb.of_homeomorph e.symm))
      · exact absurd (h.trans (emb_subtype _)) h1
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
theorem cover_closed_top
    (hdP : ∀ T : Set (Cone Z₂), (Cone Z₂ ≼ T) ∨ ∃ k, T ≼ Σ _ : Fin k, M)
    (h1 : ¬ ((Σ _ : ℕ, Cone Z₁) ≼ Cone (Cone Z₂)))
    (h5 : ¬ ((Σ _ : ℕ, Cone Z₁) ≼ Σ _ : ℕ, Cone Z₂))
    (h6 : ¬ (Cone (Cone Z₂) ≼ Flag Z₁ Z₂))
    (h7 : (Σ _ : ℕ, M) ≼ Σ _ : ℕ, Cone Z₁)
    (S : Set (Flag Z₁ Z₂ ⊕ Cone (Cone Z₂)))
    (hS : (Σ _ : ℕ, Cone Z₁) ⊕ Cone (Cone Z₂) ≼ S) :
    (S ≼ (Σ _ : ℕ, Cone Z₁) ⊕ Cone (Cone Z₂)) ∨ (Flag Z₁ Z₂ ⊕ Cone (Cone Z₂) ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  obtain ⟨e₂⟩ := nonempty_homeomorph_sum_traces (Sum.inl ⁻¹' S : Set (Flag Z₁ Z₂))
  have hd' : ∀ T : Set (Cone Z₂), (Cone Z₂ ≼ T) ∨ (T ≼ Σ _ : ℕ, M) := fun T ↦
    (hdP T).imp id fun ⟨k, hk⟩ ↦ hk.trans (fin_sigma_emb_nat_sigma k)
  rcases sigma_subset_dichotomy (V := Cone Z₂) (Z := Cone Z₂) (W := Σ _ : ℕ, M)
    (Sum.inr ⁻¹' (Sum.inl ⁻¹' S : Set (Flag Z₁ Z₂))) hd' with h3 | ⟨J, h3⟩
  · have hS' := (hS.trans (Emb.of_homeomorph e)).trans
      (Emb.sum (Emb.of_homeomorph e₂) (Emb.refl _))
    have hQ : (Σ _ : ℕ, Cone Z₁) ≼
        (Sum.inl ⁻¹' (Sum.inl ⁻¹' S : Set (Flag Z₁ Z₂)) : Set (Σ _ : ℕ, Cone Z₁)) := by
      rcases Cone.omega_emb_sum (emb_inl.trans hS') with h | h
      · rcases Cone.omega_emb_sum h with h | h
        · exact h
        · exact absurd (h.trans (emb_subtype _)) h5
      · exact absurd (h.trans (emb_subtype _)) h1
    have hH : Cone (Cone Z₂) ≼ (Sum.inr ⁻¹' S : Set (Cone (Cone Z₂))) := by
      rcases Cone.emb_sum ((emb_inr.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact absurd (h.trans (emb_subtype _)) h6
      · exact h
    exact .inr ((Emb.sum ((Emb.sum hQ h3).trans (Emb.of_homeomorph e₂.symm)) hH).trans
      (Emb.of_homeomorph e.symm))
  · have hM : (Σ _ : ℕ, Σ _ : ℕ, M) ≼ Σ _ : ℕ, Cone Z₁ :=
      (Emb.sigma fun _ ↦ h7).trans sigma_nat_sigma_nat
    refine .inl ((Emb.of_homeomorph e).trans ((Emb.sum ((Emb.of_homeomorph e₂).trans
      (Emb.sum (emb_subtype _) (h3.trans (Emb.sum (Emb.refl _) hM)))) (emb_subtype _)).trans ?_))
    have hx : (Σ _ : ℕ, Cone Z₁) ⊕ ((Σ _ : Fin J, Cone Z₂) ⊕ (Σ _ : ℕ, Cone Z₁)) ≼
        (Σ _ : ℕ, Cone Z₁) ⊕ (Σ _ : Fin J, Cone Z₂) :=
      ((Emb.sum (Emb.refl _) (Emb.of_homeomorph (Homeomorph.sumComm _ _))).trans
        (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _).symm)).trans
        (Emb.sum sigma_nat_sum_self (Emb.refl _))
    exact ((Emb.sum hx (Emb.refl _)).trans (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _))).trans
      (Emb.sum (Emb.refl _) (SCone.sum_emb (X := fun _ ↦ Cone Z₂) J))

end flag

end Funktor.Open.P58
