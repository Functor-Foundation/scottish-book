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
import Funktor.Open.P58.Exact

/-!
# Normal forms modulo small spaces (towards Scottish Book Problem 58, part (b))

For countable sets of Cantor-Bendixson rank `λ + n` (`λ` an infinite limit ordinal) the role of the
point in the structure theorem of `Exact.lean` is played by the *small* spaces: those with an empty
derivative of some order below `λ`. This file is the abstract part of that argument.

A `SmallPkg` consists of a class of spaces `Small`, a space `L` (in the application: a space of
rank exactly `λ`) and a sequence of small spaces `Q n` (in the application: clopen neighbourhoods
of points of quickly growing ranks), with the properties listed in the structure. The cone
`SCone Q` is the second base space.

A space is in *normal form modulo small spaces* over a family `P` (`SmallPkg.IsNFs`) if it is
small or in normal form over `P` (`IsNF`). Assuming that every member of the family absorbs small
spaces (`SmallPkg.Absorbs`) and that the family contains a copy of `L`:

* `SmallPkg.IsNFs.sum`, `SmallPkg.IsNFs.sigma`, `SmallPkg.IsNFs.of_subset_sigma`: closure under
  sums, countable sums and subspaces of countable sums;
* `SmallPkg.nfs_tail`: a cone over blocks in normal form modulo small spaces is, after removing
  finitely many blocks, small, or mutually embeddable with `SCone Q`, or mutually embeddable with
  the cone over a **nonempty** sum of members;
* `SmallPkg.ExtN.isNFs_subset`: if every subspace of every prime is in normal form modulo small
  spaces and the family contains copies of `L` and of `SCone Q`, then the same holds for the
  family extended by the cones over nonempty sums of members (`ExtN`), and the extended family
  again absorbs small spaces (`SmallPkg.ExtN.absorbs`).

Nothing here mentions ordinals: the package is instantiated in a later file.
-/

namespace Funktor.Open.P58

open Set Filter Topology

section split

/-- A disjoint sum splits along a predicate on the indices. -/
theorem nonempty_homeomorph_sigma_split {κ : Type*} {B : κ → Type*} [∀ k, TopologicalSpace (B k)]
    (p : κ → Prop) :
    Nonempty ((Σ k, B k) ≃ₜ (Σ k : {k // p k}, B k) ⊕ (Σ k : {k // ¬ p k}, B k)) := by
  classical
  let f : (Σ k, B k) → (Σ k : {k // p k}, B k) ⊕ (Σ k : {k // ¬ p k}, B k) := fun x ↦
    if h : p x.1 then .inl ⟨⟨x.1, h⟩, x.2⟩ else .inr ⟨⟨x.1, h⟩, x.2⟩
  let g : (Σ k : {k // p k}, B k) ⊕ (Σ k : {k // ¬ p k}, B k) → (Σ k, B k) :=
    Sum.elim (fun y ↦ ⟨y.1.1, y.2⟩) (fun y ↦ ⟨y.1.1, y.2⟩)
  have hf : Continuous f := by
    refine continuous_sigma fun k ↦ ?_
    by_cases h : p k
    · have hfk : (fun x : B k ↦ f ⟨k, x⟩) = fun x ↦ .inl ⟨⟨k, h⟩, x⟩ := by
        funext x
        simp [f, h]
      rw [hfk]
      exact continuous_inl.comp
        (continuous_sigmaMk (σ := fun k : {k // p k} ↦ B k) (i := ⟨k, h⟩))
    · have hfk : (fun x : B k ↦ f ⟨k, x⟩) = fun x ↦ .inr ⟨⟨k, h⟩, x⟩ := by
        funext x
        simp [f, h]
      rw [hfk]
      exact continuous_inr.comp
        (continuous_sigmaMk (σ := fun k : {k // ¬ p k} ↦ B k) (i := ⟨k, h⟩))
  have hg : Continuous g := Continuous.sumElim
    (continuous_sigma fun k ↦ continuous_sigmaMk (σ := B) (i := k.1))
    (continuous_sigma fun k ↦ continuous_sigmaMk (σ := B) (i := k.1))
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            continuous_toFun := hf, continuous_invFun := hg }⟩
  · rintro ⟨k, x⟩
    by_cases h : p k <;> simp [f, g, h]
  · rintro (⟨⟨k, hk⟩, x⟩ | ⟨⟨k, hk⟩, x⟩) <;> simp [f, g, hk]

/-- A space that embeds in a block embeds in the cone over countably many copies of it together
with one more copy: `Cone Z ⊕ D ≼ Cone Z` whenever `D ≼ Z`. -/
theorem cone_absorb {Z D : Type*} [TopologicalSpace Z] [TopologicalSpace D] (h : D ≼ Z) :
    Cone Z ⊕ D ≼ Cone Z := by
  have h1 : (Σ _ : Fin 1, Z) ⊕ Cone Z ≼ Cone Z := SCone.sum_emb (X := fun _ : ℕ ↦ Z) 1
  exact ((Emb.of_homeomorph (Homeomorph.sumComm (Cone Z) D)).trans
    (Emb.sum (h.trans emb_fin_one) (Emb.refl _))).trans h1

end split

/-- A class of *small* spaces with two base spaces: `L` and the cone `SCone Q` over a sequence of
small spaces. -/
structure SmallPkg where
  /-- The small spaces. -/
  Small : ∀ (X : Type) [TopologicalSpace X], Prop
  /-- The first base space: the least space that is not small. -/
  L : Type
  [topL : TopologicalSpace L]
  /-- The blocks of the second base space. -/
  Q : ℕ → Type
  [topQ : ∀ n, TopologicalSpace (Q n)]
  small_mono : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    (X ≼ Y) → Small Y → Small X
  small_sum : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    Small X → Small Y → Small (X ⊕ Y)
  small_emb : ∀ {X : Type} [TopologicalSpace X], Small X → (X ≼ L)
  omega_L : (Σ _ : ℕ, L) ≼ L
  sub_L : ∀ S : Set L, Small S ∨ (L ≼ S)
  small_Q : ∀ n, Small (Q n)
  scone_emb : ∀ {D : ℕ → Type} [∀ n, TopologicalSpace (D n)],
    (∀ n, Small (D n)) → (SCone D ≼ SCone Q)
  scone_small_or : ∀ {D : ℕ → Type} [∀ n, TopologicalSpace (D n)],
    (∀ n, Small (D n)) → Small (SCone D) ∨ (SCone Q ≼ SCone D)

attribute [instance] SmallPkg.topL SmallPkg.topQ

namespace SmallPkg

variable (K : SmallPkg)

section basic

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D]

theorem small_of_isEmpty [IsEmpty X] : K.Small X :=
  K.small_mono ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩ (K.small_Q 0)

/-- A countable sum of spaces that embed in `L` embeds in `L`. -/
theorem sigma_emb_L_of_emb {κ : Type} [Countable κ] {B : κ → Type} [∀ k, TopologicalSpace (B k)]
    (h : ∀ k, B k ≼ K.L) : (Σ k, B k) ≼ K.L := by
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  exact ((Emb.sigma' h).trans
    ⟨Sigma.map f fun _ x ↦ x, (isEmbedding_sigmaMap (σ := fun _ : κ ↦ K.L)
      (τ := fun _ : ℕ ↦ K.L) hf).mpr fun _ ↦ IsEmbedding.id⟩).trans K.omega_L

/-- A countable sum of small spaces embeds in `L`. -/
theorem sigma_emb_L {κ : Type} [Countable κ] {B : κ → Type} [∀ k, TopologicalSpace (B k)]
    (h : ∀ k, K.Small (B k)) : (Σ k, B k) ≼ K.L :=
  K.sigma_emb_L_of_emb fun k ↦ K.small_emb (h k)

/-- A countable sum of small spaces is small or contains a copy of `L`. -/
theorem sigma_small_or {κ : Type} [Countable κ] {B : κ → Type} [∀ k, TopologicalSpace (B k)]
    (h : ∀ k, K.Small (B k)) : K.Small (Σ k, B k) ∨ (K.L ≼ Σ k, B k) := by
  obtain ⟨f, hf⟩ := K.sigma_emb_L h
  rcases K.sub_L (range f) with hs | hl
  · exact Or.inl (K.small_mono (emb_set_of_forall_mem hf _ fun x ↦ mem_range_self x) hs)
  · exact Or.inr (hl.trans (emb_of_range hf))

theorem L_sum_L : K.L ⊕ K.L ≼ K.L :=
  (sum_emb_sigma_nat emb_sigma_nat_self emb_sigma_nat_self).trans K.omega_L

/-- `L` absorbs small spaces. -/
theorem L_absorb (h : K.Small D) : K.L ⊕ D ≼ K.L :=
  (Emb.sum (Emb.refl _) (K.small_emb h)).trans K.L_sum_L

/-- A subspace of `SCone Q` is small, or equivalent to `L`, or equivalent to `SCone Q`. -/
theorem sub_scone_Q (E : Set (SCone K.Q)) :
    K.Small E ∨ ((E ≼ K.L) ∧ (K.L ≼ E)) ∨ ((E ≼ SCone K.Q) ∧ (SCone K.Q ≼ E)) := by
  have hb : ∀ n, K.Small (SCone.blockOf E n) := fun n ↦
    K.small_mono (emb_subtype _) (K.small_Q n)
  by_cases htop : SCone.top ∈ E
  · obtain ⟨e⟩ := SCone.nonempty_homeomorph_of_top_mem E htop
    rcases K.scone_small_or hb with hs | hq
    · exact Or.inl (K.small_mono (Emb.of_homeomorph e) hs)
    · exact Or.inr (Or.inr ⟨emb_subtype E, hq.trans (Emb.of_homeomorph e.symm)⟩)
  · obtain ⟨e⟩ := SCone.nonempty_homeomorph_sigma_of_top_notMem E htop
    rcases K.sigma_small_or hb with hs | hl
    · exact Or.inl (K.small_mono (Emb.of_homeomorph e) hs)
    · exact Or.inr (Or.inl ⟨(Emb.of_homeomorph e).trans (K.sigma_emb_L hb),
        hl.trans (Emb.of_homeomorph e.symm)⟩)

/-- The sequence `D, Q 0, Q 1, …`. -/
def Shift (D : Type) (Q : ℕ → Type) : ℕ → Type
  | 0 => D
  | n + 1 => Q n

instance (D : Type) [TopologicalSpace D] (Q : ℕ → Type) [∀ n, TopologicalSpace (Q n)] :
    ∀ n, TopologicalSpace (Shift D Q n)
  | 0 => inferInstanceAs (TopologicalSpace D)
  | n + 1 => inferInstanceAs (TopologicalSpace (Q n))

/-- `SCone Q` absorbs small spaces. -/
theorem scone_Q_absorb (h : K.Small D) : SCone K.Q ⊕ D ≼ SCone K.Q := by
  have hsm : ∀ n, K.Small (Shift D K.Q n)
    | 0 => h
    | n + 1 => K.small_Q n
  have h1 : (Σ n : Fin 1, Shift D K.Q n) ⊕ SCone K.Q ≼ SCone (Shift D K.Q) :=
    SCone.sum_emb (X := Shift D K.Q) 1
  have h0 : D ≼ Σ n : Fin 1, Shift D K.Q n :=
    ⟨@Sigma.mk (Fin 1) (fun n ↦ Shift D K.Q n) 0, IsEmbedding.sigmaMk⟩
  exact (((Emb.of_homeomorph (Homeomorph.sumComm (SCone K.Q) D)).trans
    (Emb.sum h0 (Emb.refl _))).trans h1).trans (K.scone_emb hsm)

end basic

section nfs

variable {ι : Type} (P : ι → Type) [∀ i, TopologicalSpace (P i)]

/-- `T` is small or in normal form over the family `P`. -/
def IsNFs (T : Type) [TopologicalSpace T] : Prop := K.Small T ∨ IsNF P T

/-- Every member of the family absorbs small spaces. -/
def Absorbs : Prop := ∀ (i : ι) (D : Type) [TopologicalSpace D], K.Small D → (P i ⊕ D ≼ P i)

variable {K P} {T T' D : Type} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace D]

theorem IsNFs.congr (h : K.IsNFs P T) (h₁ : T ≼ T') (h₂ : T' ≼ T) : K.IsNFs P T' :=
  h.elim (fun hs ↦ Or.inl (K.small_mono h₂ hs)) fun hn ↦ Or.inr (hn.congr h₁ h₂)

variable (K) in
/-- A space in normal form is small (the empty sum) or contains a prime and absorbs small
spaces. -/
theorem small_or_of_isNF (hab : K.Absorbs P) (h : IsNF P T) :
    K.Small T ∨ ((∃ i, P i ≼ T) ∧
      ∀ (D : Type) [TopologicalSpace D], K.Small D → (T ⊕ D ≼ T)) := by
  obtain ⟨Q, hQ, π, e₁, e₂⟩ := h
  rcases isEmpty_or_nonempty Q with hE | ⟨⟨q⟩⟩
  · have hE' : IsEmpty (LSum P π) := ⟨fun x ↦ hE.false x.1⟩
    exact Or.inl (K.small_mono e₁ K.small_of_isEmpty)
  · refine Or.inr ⟨⟨π q, Emb.trans ⟨@Sigma.mk Q (fun q ↦ P (π q)) q, IsEmbedding.sigmaMk⟩ e₂⟩,
      fun D _ hD ↦ ?_⟩
    exact ((Emb.sum e₁ (Emb.refl D)).trans
      (absorb_sigma (Z := fun q ↦ P (π q)) q (hab (π q) D hD))).trans e₂

/-- A small space embeds in every member. -/
theorem small_emb_mem (hab : K.Absorbs P) (hD : K.Small D) : ∀ m, D ≼ Mem P m
  | (i, false) => emb_inr.trans (hab i D hD)
  | (i, true) => (emb_inr.trans (hab i D hD)).trans emb_sigma_nat_self

theorem IsNFs.sum (hab : K.Absorbs P) (h : K.IsNFs P T) (h' : K.IsNFs P T') :
    K.IsNFs P (T ⊕ T') := by
  rcases h with hs | hn
  · rcases h' with hs' | hn'
    · exact Or.inl (K.small_sum hs hs')
    · rcases K.small_or_of_isNF hab hn' with hs' | ⟨-, habs⟩
      · exact Or.inl (K.small_sum hs hs')
      · exact Or.inr (hn'.congr emb_inr
          ((Emb.of_homeomorph (Homeomorph.sumComm T T')).trans (habs T hs)))
  · rcases h' with hs' | hn'
    · rcases K.small_or_of_isNF hab hn with hs | ⟨-, habs⟩
      · exact Or.inl (K.small_sum hs hs')
      · exact Or.inr (hn.congr emb_inl (habs T' hs'))
    · exact Or.inr (hn.sum hn')

/-- A countable sum of spaces in normal form modulo small spaces is in normal form modulo small
spaces. -/
theorem IsNFs.sigma (hab : K.Absorbs P) (hL : ∃ i, (P i ≼ K.L) ∧ (K.L ≼ P i)) {κ : Type}
    [Countable κ] {B : κ → Type} [∀ k, TopologicalSpace (B k)] (h : ∀ k, K.IsNFs P (B k)) :
    K.IsNFs P (Σ k, B k) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigma_split (B := B) fun k ↦ K.Small (B k)
  have hsm : ∀ k : {k // K.Small (B k)}, K.Small (B k) := fun k ↦ k.2
  have h1 : K.IsNFs P (Σ k : {k // K.Small (B k)}, B k) := by
    rcases K.sigma_small_or hsm with hs | hl
    · exact Or.inl hs
    · obtain ⟨i, hi1, hi2⟩ := hL
      exact Or.inr ((IsNF.prime (P := P) i).congr (hi1.trans hl) ((K.sigma_emb_L hsm).trans hi2))
  have h2 : K.IsNFs P (Σ k : {k // ¬ K.Small (B k)}, B k) :=
    Or.inr (IsNF.sigma fun k ↦ (h k).resolve_left k.2)
  exact (IsNFs.sum hab h1 h2).congr (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)

/-- If every subspace of each summand is in normal form modulo small spaces, so is every subspace
of a countable disjoint sum. -/
theorem IsNFs.of_subset_sigma (hab : K.Absorbs P) (hL : ∃ i, (P i ≼ K.L) ∧ (K.L ≼ P i))
    {κ : Type} [Countable κ] {B : κ → Type} [∀ k, TopologicalSpace (B k)]
    (h : ∀ k (S : Set (B k)), K.IsNFs P S) (S : Set (Σ k, B k)) : K.IsNFs P S := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigma_traces S
  exact (IsNFs.sigma hab hL fun k ↦ h k _).congr (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)

/-- Subspaces of members are in normal form modulo small spaces. -/
theorem isNFs_subset_mem (hab : K.Absorbs P) (hL : ∃ i, (P i ≼ K.L) ∧ (K.L ≼ P i))
    (hU : ∀ i (S : Set (P i)), K.IsNFs P S) : ∀ m (S : Set (Mem P m)), K.IsNFs P S
  | (i, false), S => hU i S
  | (i, true), S => IsNFs.of_subset_sigma hab hL (B := fun _ : ℕ ↦ P i) (fun _ S ↦ hU i S) S

/-- A cone over blocks in normal form modulo small spaces is, after removing finitely many
blocks, small, or mutually embeddable with `SCone Q`, or mutually embeddable with the cone over a
nonempty sum of members. -/
theorem nfs_tail [Finite ι] (hab : K.Absorbs P) {B : ℕ → Type} [∀ n, TopologicalSpace (B n)]
    (h : ∀ n, K.IsNFs P (B n)) :
    ∃ J : ℕ, K.Small (SCone fun n ↦ B (n + J)) ∨
      ((SCone (fun n ↦ B (n + J)) ≼ SCone K.Q) ∧ (SCone K.Q ≼ SCone fun n ↦ B (n + J))) ∨
      ∃ D : Set (ι × Bool), D.Nonempty ∧
        (Cone (Σ m : D, Mem P m.1) ≼ SCone fun n ↦ B (n + J)) ∧
        (SCone (fun n ↦ B (n + J)) ≼ Cone (Σ m : D, Mem P m.1)) := by
  let D : Set (ι × Bool) := {m | ∃ᶠ n in atTop, Mem P m ≼ B n}
  have hev : ∀ᶠ n in atTop, ∀ m, Mem P m ≼ B n → m ∈ D := by
    rw [eventually_all]
    intro m
    by_cases hm : m ∈ D
    · exact Eventually.of_forall fun _ _ ↦ hm
    · filter_upwards [not_frequently.mp hm] with n hn h using absurd h hn
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  refine ⟨J, ?_⟩
  rcases D.eq_empty_or_nonempty with hD | ⟨m₀, hm₀⟩
  · have hsm : ∀ n, K.Small (B (n + J)) := fun n ↦ by
      rcases h (n + J) with hs | hn
      · exact hs
      · rcases K.small_or_of_isNF hab hn with hs | ⟨⟨i, hi⟩, -⟩
        · exact hs
        · have hmem : ((i, false) : ι × Bool) ∈ D := hJ (n + J) (Nat.le_add_left J n) (i, false) hi
          rw [hD] at hmem
          exact absurd hmem (notMem_empty _)
    rcases K.scone_small_or hsm with hs | hq
    · exact Or.inl hs
    · exact Or.inr (Or.inl ⟨K.scone_emb hsm, hq⟩)
  · refine Or.inr (Or.inr ⟨D, ⟨m₀, hm₀⟩,
      SCone.cone_sigma_emb_of_frequently (X := fun n ↦ B (n + J))
        (Z := fun m : D ↦ Mem P m.1) fun m ↦ ?_, ?_⟩)
    · rw [frequently_atTop]
      intro a
      obtain ⟨b, hb, hmb⟩ := frequently_atTop.mp m.2 (a + J)
      refine ⟨b - J, by omega, ?_⟩
      have hbJ : b - J + J = b := by omega
      show Mem P m.1 ≼ B (b - J + J)
      rw [hbJ]
      exact hmb
    · have hk : ∀ n, FinEmb (B (n + J)) (Σ m : D, Mem P m.1) := fun n ↦ by
        rcases h (n + J) with hs | hn
        · exact FinEmb.of_emb ((small_emb_mem hab hs m₀).trans (mem_emb_sigma D ⟨m₀, hm₀⟩))
        · exact hn.finEmb_members D (hJ (n + J) (Nat.le_add_left J n))
      choose k hk using hk
      exact SCone.emb_cone_of_blocks (X := fun n ↦ B (n + J)) k hk

end nfs

section ext

variable {ι : Type} (P : ι → Type) [∀ i, TopologicalSpace (P i)]

/-- The extended family: the primes and the cones over the sums of nonempty sets of members. -/
def ExtN : ι ⊕ {D : Set (ι × Bool) // D.Nonempty} → Type
  | .inl i => P i
  | .inr D => Cone (Σ m : D.1, Mem P m.1)

instance : ∀ s, TopologicalSpace (ExtN P s)
  | .inl i => inferInstanceAs (TopologicalSpace (P i))
  | .inr D => inferInstanceAs (TopologicalSpace (Cone (Σ m : D.1, Mem P m.1)))

variable {K P}

theorem IsNFs.up {T : Type} [TopologicalSpace T] (h : K.IsNFs P T) : K.IsNFs (ExtN P) T :=
  h.imp id fun hn ↦ hn.map Sum.inl fun i ↦ ⟨Emb.refl (P i), Emb.refl (P i)⟩

/-- The extended family absorbs small spaces. -/
theorem ExtN.absorbs (hab : K.Absorbs P) : K.Absorbs (ExtN P) := by
  intro s D _ hD
  rcases s with i | ⟨D₀, m₀, hm₀⟩
  · exact hab i D hD
  · exact cone_absorb ((small_emb_mem hab hD m₀).trans (mem_emb_sigma D₀ ⟨m₀, hm₀⟩))

/-- Subspaces of a cone over a sum of members are in normal form modulo small spaces over the
extended family. -/
theorem ExtN.isNFs_subset_cone [Finite ι] (hab : K.Absorbs P)
    (hL : ∃ i, (P i ≼ K.L) ∧ (K.L ≼ P i)) (hQ : ∃ i, (P i ≼ SCone K.Q) ∧ (SCone K.Q ≼ P i))
    (hU : ∀ i (S : Set (P i)), K.IsNFs P S) (D₀ : Set (ι × Bool))
    (E : Set (Cone (Σ m : D₀, Mem P m.1))) : K.IsNFs (ExtN P) E := by
  have hab' : K.Absorbs (ExtN P) := ExtN.absorbs hab
  have hL' : ∃ s, (ExtN P s ≼ K.L) ∧ (K.L ≼ ExtN P s) := by
    obtain ⟨i, hi⟩ := hL
    exact ⟨.inl i, hi⟩
  have hblock : ∀ n, K.IsNFs P (SCone.blockOf E n) := fun n ↦
    IsNFs.of_subset_sigma hab hL (B := fun m : D₀ ↦ Mem P m.1)
      (fun m S ↦ isNFs_subset_mem hab hL hU m.1 S) _
  by_cases htop : SCone.top ∈ E
  · obtain ⟨e⟩ := SCone.nonempty_homeomorph_of_top_mem E htop
    obtain ⟨J, hJ⟩ := nfs_tail hab hblock
    have htail : K.IsNFs (ExtN P) (SCone fun n ↦ SCone.blockOf E (n + J)) := by
      rcases hJ with hs | ⟨h1, h2⟩ | ⟨D, hD, h1, h2⟩
      · exact Or.inl hs
      · obtain ⟨i, hi1, hi2⟩ := hQ
        exact Or.inr ((IsNF.prime (P := ExtN P) (.inl i)).congr (hi1.trans h2) (h1.trans hi2))
      · exact Or.inr ((IsNF.prime (P := ExtN P) (.inr ⟨D, hD⟩)).congr h1 h2)
    have hsum : K.IsNFs (ExtN P) ((Σ n : Fin J, SCone.blockOf E n) ⊕
        SCone fun n ↦ SCone.blockOf E (n + J)) :=
      IsNFs.sum hab' (IsNFs.sigma hab' hL' fun n : Fin J ↦ (hblock n).up) htail
    exact (hsum.congr (SCone.sum_emb (X := fun n ↦ SCone.blockOf E n) J)
      (SCone.emb_split (X := fun n ↦ SCone.blockOf E n) J)).congr
      (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)
  · obtain ⟨e⟩ := SCone.nonempty_homeomorph_sigma_of_top_notMem E htop
    exact (IsNFs.sigma hab hL hblock).up.congr (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)

/-- **Structure theorem modulo small spaces.** If the family absorbs small spaces, contains
copies of `L` and of `SCone Q`, and every subspace of every prime is in normal form modulo small
spaces, then every subspace of every space of the extended family is in normal form modulo small
spaces over the extended family. -/
theorem ExtN.isNFs_subset [Finite ι] (hab : K.Absorbs P)
    (hL : ∃ i, (P i ≼ K.L) ∧ (K.L ≼ P i)) (hQ : ∃ i, (P i ≼ SCone K.Q) ∧ (SCone K.Q ≼ P i))
    (hU : ∀ i (S : Set (P i)), K.IsNFs P S) : ∀ s (S : Set (ExtN P s)), K.IsNFs (ExtN P) S
  | .inl i, S => (hU i S).up
  | .inr D, S => ExtN.isNFs_subset_cone hab hL hQ hU D.1 S

end ext

end SmallPkg

end Funktor.Open.P58
