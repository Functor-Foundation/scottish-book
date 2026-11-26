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
import Funktor.Open.P58.SCone

/-!
# Embeddability and constructions of embeddings (towards Scottish Book Problem 58)

`X ≼ Y` means that `X` is homeomorphic to a subspace of `Y`. This file collects the constructions:
monotonicity of sums and cones, passing to a subsequence of blocks, and regrouping of blocks
(`SCone.emb_cone_of_blocks`: if every block embeds in a finite sum of copies of `Z`, the cone
embeds in the cone over `Z`).
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

/-- `X` is homeomorphic to a subspace of `Y`. -/
def Emb (X : Type*) (Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ f : X → Y, IsEmbedding f

@[inherit_doc] infix:25 " ≼ " => Emb

section basic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem Emb.refl (X : Type*) [TopologicalSpace X] : X ≼ X := ⟨id, IsEmbedding.id⟩

theorem Emb.trans (h₁ : X ≼ Y) (h₂ : Y ≼ Z) : X ≼ Z := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf⟩

theorem Emb.of_homeomorph (e : X ≃ₜ Y) : X ≼ Y := ⟨e, e.isEmbedding⟩

theorem emb_subtype (s : Set X) : s ≼ X := ⟨Subtype.val, IsEmbedding.subtypeVal⟩

theorem emb_inclusion {s t : Set X} (h : s ⊆ t) : s ≼ t := ⟨inclusion h, IsEmbedding.inclusion h⟩

end basic

section sigma

variable {X Y : ℕ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]

/-- Blockwise embeddings give an embedding of the disjoint sums. -/
theorem Emb.sigma (h : ∀ n, X n ≼ Y n) : (Σ n, X n) ≼ Σ n, Y n := by
  choose f hf using h
  exact ⟨Sigma.map id f, (isEmbedding_sigmaMap Function.injective_id).mpr hf⟩

/-- The disjoint sum of the blocks embeds in the cone. -/
theorem emb_sigma_scone : (Σ n, X n) ≼ SCone X := ⟨SCone.mk, SCone.isOpenEmbedding_mk.isEmbedding⟩

/-- Blockwise embeddings give an embedding of the cones. -/
theorem SCone.emb_of_blocks (h : ∀ n, X n ≼ Y n) : SCone X ≼ SCone Y := by
  choose f hf using h
  refine ⟨SCone.lift (Sigma.map id f), SCone.isEmbedding_lift _
    ((isEmbedding_sigmaMap Function.injective_id).mpr hf) (fun N ↦ ⟨N, fun p hp ↦ hp⟩)
    (fun M ↦ ⟨M, fun p hp ↦ hp⟩)⟩

/-- The cone over a subsequence of the blocks embeds in the cone. -/
theorem SCone.emb_subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    SCone (fun n ↦ X (φ n)) ≼ SCone X := by
  refine ⟨SCone.lift (Sigma.map φ fun _ x ↦ x), SCone.isEmbedding_lift _
    ((isEmbedding_sigmaMap hφ.injective).mpr fun _ ↦ IsEmbedding.id) (fun N ↦ ⟨N, fun p hp ↦ ?_⟩)
    (fun M ↦ ⟨φ M, fun p hp ↦ ?_⟩)⟩
  · exact hp.trans (hφ.id_le p.1)
  · exact hφ.le_iff_le.mp hp

end sigma

section sum

variable {X Y X' Y' T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace T]

/-- A map out of a sum is an embedding if it is an embedding on each summand and the summand can
be read off continuously from the image. -/
theorem isEmbedding_sum_of_index (G : X ⊕ Y → T) (hl : IsEmbedding fun x ↦ G (.inl x))
    (hr : IsEmbedding fun y ↦ G (.inr y)) (c : T → Bool) (hc : Continuous c)
    (hcl : ∀ x, c (G (.inl x)) = true) (hcr : ∀ y, c (G (.inr y)) = false) : IsEmbedding G := by
  have hcont : Continuous G := continuous_sum_dom.mpr ⟨hl.continuous, hr.continuous⟩
  refine ⟨isInducing_iff_nhds.mpr ?_, ?_⟩
  · rintro (x | y)
    · refine le_antisymm (hcont.tendsto _).le_comap ?_
      intro U hU
      rw [nhds_inl, mem_map, hl.isInducing.nhds_eq_comap, mem_comap] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      rw [mem_comap]
      refine ⟨V ∩ c ⁻¹' {true}, inter_mem hV
        (((isOpen_discrete ({true} : Set Bool)).preimage hc).mem_nhds (hcl x)), ?_⟩
      rintro (x' | y') ⟨h1, h2⟩
      · exact hVU h1
      · exact absurd ((hcr y').symm.trans h2) (by simp)
    · refine le_antisymm (hcont.tendsto _).le_comap ?_
      intro U hU
      rw [nhds_inr, mem_map, hr.isInducing.nhds_eq_comap, mem_comap] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      rw [mem_comap]
      refine ⟨V ∩ c ⁻¹' {false}, inter_mem hV
        (((isOpen_discrete ({false} : Set Bool)).preimage hc).mem_nhds (hcr y)), ?_⟩
      rintro (x' | y') ⟨h1, h2⟩
      · exact absurd ((hcl x').symm.trans h2) (by simp)
      · exact hVU h1
  · rintro (x | y) (x' | y') h
    · rw [hl.injective h]
    · exact absurd ((hcl x).symm.trans ((congrArg c h).trans (hcr y'))) (by simp)
    · exact absurd ((hcl x').symm.trans ((congrArg c h.symm).trans (hcr y))) (by simp)
    · rw [hr.injective h]

theorem isEmbedding_sumMap {f : X → X'} {g : Y → Y'} (hf : IsEmbedding f) (hg : IsEmbedding g) :
    IsEmbedding (Sum.map f g) :=
  isEmbedding_sum_of_index _ (IsOpenEmbedding.inl.isEmbedding.comp hf)
    (IsOpenEmbedding.inr.isEmbedding.comp hg) Sum.isLeft continuous_isLeft (fun _ ↦ rfl)
    (fun _ ↦ rfl)

theorem Emb.sum (h₁ : X ≼ X') (h₂ : Y ≼ Y') : X ⊕ Y ≼ X' ⊕ Y' := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨Sum.map f g, isEmbedding_sumMap hf hg⟩

theorem emb_inl : X ≼ X ⊕ Y := ⟨Sum.inl, IsOpenEmbedding.inl.isEmbedding⟩

theorem emb_inr : Y ≼ X ⊕ Y := ⟨Sum.inr, IsOpenEmbedding.inr.isEmbedding⟩

end sum

section regroup

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {Z : Type u} [TopologicalSpace Z]

/-- Offsets of the blocks in the regrouping lemma. -/
def offset (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => offset k n + k n + 1

theorem offset_lt_succ (k : ℕ → ℕ) (n : ℕ) : offset k n + k n < offset k (n + 1) := by
  simp [offset]

theorem offset_strictMono (k : ℕ → ℕ) : StrictMono (offset k) :=
  strictMono_nat_of_lt_succ fun n ↦ (Nat.le_add_right _ _).trans_lt (offset_lt_succ k n)

theorem le_offset (k : ℕ → ℕ) (n : ℕ) : n ≤ offset k n := (offset_strictMono k).id_le n

/-- The cone over finite sums of copies of `Z` (of varying sizes) embeds in the cone over `Z`. -/
theorem SCone.emb_cone_finSum (k : ℕ → ℕ) :
    SCone (fun n ↦ Σ _ : Fin (k n), Z) ≼ Cone Z := by
  classical
  let G : (Σ n, Σ _ : Fin (k n), Z) → Σ _ : ℕ, Z := fun p ↦ ⟨offset k p.1 + p.2.1, p.2.2⟩
  have hidx : ∀ (n : ℕ) (i : Fin (k n)),
      Nat.findGreatest (fun m ↦ offset k m ≤ offset k n + i) (offset k n + i) = n := by
    intro n i
    rw [Nat.findGreatest_eq_iff]
    refine ⟨(le_offset k n).trans (Nat.le_add_right _ _), fun _ ↦ Nat.le_add_right _ _, ?_⟩
    intro m hm _ hle
    have h1 : offset k (n + 1) ≤ offset k m := (offset_strictMono k).monotone hm
    have h2 := offset_lt_succ k n
    have h3 : (i : ℕ) < k n := i.2
    omega
  have hG : IsEmbedding G := by
    refine isEmbedding_sigma_of_index G (fun n ↦ ?_)
      (fun p ↦ Nat.findGreatest (fun m ↦ offset k m ≤ p.1) p.1)
      (continuous_sigma fun m ↦ (continuous_const :
        Continuous fun _ : Z ↦ Nat.findGreatest (fun m' ↦ offset k m' ≤ m) m))
      (fun p ↦ hidx p.1 p.2.1)
    exact (isEmbedding_sigmaMap (σ := fun _ : Fin (k n) ↦ Z) (τ := fun _ : ℕ ↦ Z)
      (f₁ := fun i : Fin (k n) ↦ offset k n + i) (f₂ := fun _ z ↦ z)
      (fun i j h ↦ Fin.ext (Nat.add_left_cancel h))).mpr fun _ ↦ IsEmbedding.id
  refine ⟨SCone.lift G, SCone.isEmbedding_lift G hG (fun N ↦ ⟨N, fun p hp ↦ ?_⟩)
    (fun M ↦ ⟨offset k M, fun p hp ↦ ?_⟩)⟩
  · exact (hp.trans (le_offset k p.1)).trans (Nat.le_add_right _ _)
  · by_contra hlt
    have h1 : offset k (p.1 + 1) ≤ offset k M :=
      (offset_strictMono k).monotone (Nat.succ_le_of_lt (not_le.mp hlt))
    have h2 := offset_lt_succ k p.1
    have h3 : (p.2.1 : ℕ) < k p.1 := p.2.1.2
    have h4 : offset k M ≤ offset k p.1 + p.2.1 := hp
    omega

/-- If every block embeds in a finite sum of copies of `Z`, then the cone embeds in the cone
over `Z`. -/
theorem SCone.emb_cone_of_blocks (k : ℕ → ℕ) (h : ∀ n, X n ≼ Σ _ : Fin (k n), Z) :
    SCone X ≼ Cone Z :=
  (SCone.emb_of_blocks h).trans (SCone.emb_cone_finSum k)

end regroup

section subspace

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {Z : Type u} [TopologicalSpace Z]

/-- If infinitely many blocks contain a copy of `Z`, then the cone contains a copy of the cone
over `Z`. -/
theorem SCone.cone_emb_of_frequently (h : ∃ᶠ n in atTop, Z ≼ X n) : Cone Z ≼ SCone X := by
  obtain ⟨φ, hφ, hZ⟩ := extraction_of_frequently_atTop h
  exact (SCone.emb_of_blocks (X := fun _ ↦ Z) (Y := fun n ↦ X (φ n)) hZ).trans
    (SCone.emb_subseq φ hφ)

/-- The `n`-th block of a subset of a cone. -/
def SCone.blockOf (S : Set (SCone X)) (n : ℕ) : Set (X n) := {x | SCone.mk ⟨n, x⟩ ∈ S}

/-- A subspace of a cone that contains `top` is the cone over its blocks. -/
theorem SCone.nonempty_homeomorph_of_top_mem (S : Set (SCone X)) (htop : SCone.top ∈ S) :
    Nonempty (S ≃ₜ SCone fun n ↦ SCone.blockOf S n) := by
  let Φ : SCone (fun n ↦ SCone.blockOf S n) → SCone X :=
    SCone.lift (Sigma.map id fun n (x : SCone.blockOf S n) ↦ (x : X n))
  have hΦ : IsEmbedding Φ := SCone.isEmbedding_lift _
    ((isEmbedding_sigmaMap Function.injective_id).mpr fun _ ↦ IsEmbedding.subtypeVal)
    (fun N ↦ ⟨N, fun p hp ↦ hp⟩) (fun M ↦ ⟨M, fun p hp ↦ hp⟩)
  have hrange : range Φ = S := by
    ext c
    constructor
    · rintro ⟨d, rfl⟩
      induction d using SCone.rec with
      | htop => exact htop
      | hmk p => exact p.2.2
    · intro hc
      induction c using SCone.rec with
      | htop => exact ⟨SCone.top, rfl⟩
      | hmk p => exact ⟨SCone.mk ⟨p.1, ⟨p.2, hc⟩⟩, rfl⟩
  exact ⟨(hΦ.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm⟩

/-- A subspace of a cone that does not contain `top` embeds in the disjoint sum of the blocks. -/
theorem SCone.emb_sigma_of_top_notMem (S : Set (SCone X)) (htop : SCone.top ∉ S) :
    S ≼ Σ n, X n := by
  have hS : S ⊆ range (SCone.mk : (Σ n, X n) → SCone X) := by
    intro c hc
    induction c using SCone.rec with
    | htop => exact absurd hc htop
    | hmk p => exact ⟨p, rfl⟩
  exact (emb_inclusion hS).trans
    (Emb.of_homeomorph SCone.isOpenEmbedding_mk.isEmbedding.toHomeomorph.symm)

end subspace

section absorb

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Blockwise embeddings give an embedding of the disjoint sums, for any index type. -/
theorem Emb.sigma' {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] (h : ∀ i, X i ≼ Y i) : (Σ i, X i) ≼ Σ i, Y i := by
  choose f hf using h
  exact ⟨Sigma.map id f, (isEmbedding_sigmaMap Function.injective_id).mpr hf⟩

/-- One copy embeds in countably many copies. -/
theorem emb_sigma_nat_self : X ≼ Σ _ : ℕ, X :=
  ⟨fun x ↦ (⟨0, x⟩ : Σ _ : ℕ, X), IsEmbedding.sigmaMk (σ := fun _ : ℕ ↦ X) (i := 0)⟩

/-- Finitely many copies embed in countably many copies. -/
theorem fin_sigma_emb_nat_sigma (k : ℕ) : (Σ _ : Fin k, X) ≼ Σ _ : ℕ, X :=
  ⟨Sigma.map Fin.val fun _ x ↦ x, (isEmbedding_sigmaMap (σ := fun _ : Fin k ↦ X)
    (τ := fun _ : ℕ ↦ X) Fin.val_injective).mpr fun _ ↦ IsEmbedding.id⟩

/-- Two families of countably many copies embed in countably many copies. -/
theorem sigma_nat_sum_self : (Σ _ : ℕ, X) ⊕ (Σ _ : ℕ, X) ≼ Σ _ : ℕ, X := by
  refine ⟨Sum.elim (fun p ↦ (⟨2 * p.1, p.2⟩ : Σ _ : ℕ, X)) (fun p ↦ ⟨2 * p.1 + 1, p.2⟩),
    isEmbedding_sum_of_index _ ?_ ?_ (fun p ↦ decide (p.1 % 2 = 0)) ?_ (fun p ↦ by simp)
      (fun p ↦ by simp)⟩
  · exact (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ X) (τ := fun _ : ℕ ↦ X) (f₁ := fun n ↦ 2 * n)
      (f₂ := fun _ x ↦ x) (fun a b h ↦ by simpa using h)).mpr fun _ ↦ IsEmbedding.id
  · exact (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ X) (τ := fun _ : ℕ ↦ X)
      (f₁ := fun n ↦ 2 * n + 1) (f₂ := fun _ x ↦ x) (fun a b h ↦ by simpa using h)).mpr
      fun _ ↦ IsEmbedding.id
  · exact continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : X ↦ decide (n % 2 = 0))

/-- Countably many families of countably many copies embed in countably many copies. -/
theorem sigma_nat_sigma_nat : (Σ _ : ℕ, Σ _ : ℕ, X) ≼ Σ _ : ℕ, X := by
  refine ⟨fun p ↦ (⟨Nat.pair p.1 p.2.1, p.2.2⟩ : Σ _ : ℕ, X),
    isEmbedding_sigma_of_index (X := fun _ : ℕ ↦ Σ _ : ℕ, X) _ (fun n ↦ ?_)
      (fun p ↦ (Nat.unpair p.1).1) ?_ (fun p ↦ by simp)⟩
  · exact (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ X) (τ := fun _ : ℕ ↦ X)
      (f₁ := fun m ↦ Nat.pair n m) (f₂ := fun _ x ↦ x)
      (fun a b h ↦ (Nat.pair_eq_pair.mp h).2)).mpr fun _ ↦ IsEmbedding.id
  · exact continuous_sigma fun n ↦
      (continuous_const : Continuous fun _ : X ↦ (Nat.unpair n).1)

/-- Two spaces that embed in `Z` embed, as a sum, in two copies of `Z`. -/
theorem sum_emb_fin_two (h₁ : X ≼ Z) (h₂ : Y ≼ Z) : X ⊕ Y ≼ Σ _ : Fin 2, Z := by
  refine (Emb.sum h₁ h₂).trans ⟨Sum.elim (fun z ↦ (⟨0, z⟩ : Σ _ : Fin 2, Z)) (fun z ↦ ⟨1, z⟩),
    isEmbedding_sum_of_index _ (IsEmbedding.sigmaMk (σ := fun _ : Fin 2 ↦ Z) (i := 0))
      (IsEmbedding.sigmaMk (σ := fun _ : Fin 2 ↦ Z) (i := 1)) (fun p ↦ decide (p.1 = 0)) ?_
      (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  exact continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : Z ↦ decide (n = 0))

/-- Two spaces that embed in countably many copies of `Z` embed there as a sum. -/
theorem sum_emb_sigma_nat (h₁ : X ≼ Σ _ : ℕ, Z) (h₂ : Y ≼ Σ _ : ℕ, Z) : X ⊕ Y ≼ Σ _ : ℕ, Z :=
  (Emb.sum h₁ h₂).trans sigma_nat_sum_self

end absorb

end Funktor.Open.P58
