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
import Funktor.Open.P58.Emb

/-!
# Where a cone can be embedded (towards Scottish Book Problem 58)

The cone over copies of `Z` is "indecomposable": every neighbourhood of its top point contains a
copy of the whole cone. Consequently

* `Cone.emb_sum`: a cone embedded in a sum embeds in one of the summands;
* `Cone.emb_sigma`: a cone embedded in a disjoint sum embeds in one of the summands;
* `Cone.emb_scone`: a cone embedded in a cone over blocks `Y n` either embeds in one block, or
  `Z` embeds in a finite sum of blocks (the top point goes to the top point, and each copy of `Z`
  stays away from it).
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section tools

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The range of an embedding is homeomorphic to its domain. -/
theorem emb_of_range {f : X → Y} (hf : IsEmbedding f) : range f ≼ X :=
  Emb.of_homeomorph hf.toHomeomorph.symm

/-- If the image of an embedding lies in a set, the domain embeds in that set. -/
theorem emb_set_of_forall_mem {f : X → Y} (hf : IsEmbedding f) (s : Set Y) (h : ∀ x, f x ∈ s) :
    X ≼ s :=
  ⟨Set.codRestrict f s h, hf.codRestrict s h⟩

end tools

namespace SCone

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]

/-- The shift of the blocks by `N`. -/
def shift (N : ℕ) : SCone (fun n ↦ X (n + N)) → SCone X :=
  lift (Sigma.map (· + N) fun _ x ↦ x)

theorem isEmbedding_shift (N : ℕ) :
    IsEmbedding (shift N : SCone (fun n ↦ X (n + N)) → SCone X) := by
  refine isEmbedding_lift _ ((isEmbedding_sigmaMap (add_left_injective N)).mpr
    fun _ ↦ IsEmbedding.id) (fun M ↦ ⟨M, fun p hp ↦ ?_⟩) (fun M ↦ ⟨M + N, fun p hp ↦ ?_⟩)
  · exact hp.trans (Nat.le_add_right _ _)
  · exact Nat.le_of_add_le_add_right hp

omit [∀ n, TopologicalSpace (X n)] in
theorem shift_mem_tail (N : ℕ) (c : SCone (fun n ↦ X (n + N))) : shift N c ∈ tail N := by
  induction c using SCone.rec with
  | htop => exact top_mem_tail N
  | hmk p => exact mk_mem_tail.mpr (Nat.le_add_left _ _)

/-- The points outside the tail `tail K` form a finite sum of blocks. -/
theorem compl_tail_emb (K : ℕ) :
    ((tail K : Set (SCone X))ᶜ : Set (SCone X)) ≼ Σ n : Fin K, X n := by
  let j : (Σ n : Fin K, X n) → SCone X := fun p ↦ mk (Sigma.map Fin.val (fun _ x ↦ x) p)
  have hj : IsEmbedding j := isOpenEmbedding_mk.isEmbedding.comp
    ((isEmbedding_sigmaMap Fin.val_injective).mpr fun _ ↦ IsEmbedding.id)
  have hr : range j = (tail K : Set (SCone X))ᶜ := by
    ext c
    constructor
    · rintro ⟨p, rfl⟩ hmem
      exact absurd (mk_mem_tail.mp hmem) (not_le.mpr p.1.2)
    · intro hc
      induction c using SCone.rec with
      | htop => exact absurd (top_mem_tail K) hc
      | hmk p =>
        have hp : p.1 < K := not_le.mp fun h ↦ hc (mk_mem_tail.mpr h)
        exact ⟨⟨⟨p.1, hp⟩, p.2⟩, rfl⟩
  exact Emb.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).symm

end SCone

namespace Cone

variable {Z : Type u} [TopologicalSpace Z]

/-- If an embedding of a cone sends the top point into an open set, the whole cone embeds in
that open set. -/
theorem emb_of_mem_open {T : Type*} [TopologicalSpace T] {e : Cone Z → T} (he : IsEmbedding e)
    {U : Set T} (hU : IsOpen U) (htop : e SCone.top ∈ U) : Cone Z ≼ U := by
  obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp (he.continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds htop))
  exact emb_set_of_forall_mem (he.comp (SCone.isEmbedding_shift (X := fun _ ↦ Z) N)) U
    fun c ↦ hN (SCone.shift_mem_tail (X := fun _ ↦ Z) N c)

/-- A cone embedded in a sum embeds in one of the summands. -/
theorem emb_sum {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (h : Cone Z ≼ S ⊕ S') :
    (Cone Z ≼ S) ∨ (Cone Z ≼ S') := by
  obtain ⟨e, he⟩ := h
  rcases hx : e SCone.top with s | s
  · exact Or.inl ((emb_of_mem_open he isOpen_range_inl (hx ▸ mem_range_self s)).trans
      (emb_of_range IsOpenEmbedding.inl.isEmbedding))
  · exact Or.inr ((emb_of_mem_open he isOpen_range_inr (hx ▸ mem_range_self s)).trans
      (emb_of_range IsOpenEmbedding.inr.isEmbedding))

/-- A cone embedded in a disjoint sum embeds in one of the summands. -/
theorem emb_sigma {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (h : Cone Z ≼ Σ i, Y i) : ∃ i, Cone Z ≼ Y i := by
  obtain ⟨e, he⟩ := h
  refine ⟨(e SCone.top).1, (emb_of_mem_open he isOpen_range_sigmaMk ?_).trans
    (emb_of_range IsEmbedding.sigmaMk)⟩
  exact ⟨(e SCone.top).2, rfl⟩

/-- A cone embedded in a cone over blocks `Y n` embeds in one block, or else each copy of `Z` embeds
in a finite sum of blocks. -/
theorem emb_scone {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)] (h : Cone Z ≼ SCone Y) :
    (∃ n, Cone Z ≼ Y n) ∨ ∃ K, Z ≼ Σ n : Fin K, Y n := by
  obtain ⟨e, he⟩ := h
  induction hx : e SCone.top using SCone.rec with
  | hmk p =>
    left
    have hemb : IsEmbedding fun y : Y p.1 ↦ (SCone.mk ⟨p.1, y⟩ : SCone Y) :=
      SCone.isOpenEmbedding_mk.isEmbedding.comp IsEmbedding.sigmaMk
    have hopen : IsOpen (range fun y : Y p.1 ↦ (SCone.mk ⟨p.1, y⟩ : SCone Y)) := by
      have h := SCone.isOpenEmbedding_mk.isOpenMap _ (isOpen_range_sigmaMk (σ := Y) (i := p.1))
      rwa [← range_comp] at h
    exact ⟨p.1, (emb_of_mem_open he hopen (hx ▸ ⟨p.2, rfl⟩)).trans (emb_of_range hemb)⟩
  | htop =>
    right
    obtain ⟨V, hV, hVt⟩ := he.isInducing.isOpen_iff.mp (SCone.isOpen_tail (X := fun _ ↦ Z) 1)
    have htopV : (SCone.top : SCone Y) ∈ V := by
      have h1 : (SCone.top : Cone Z) ∈ e ⁻¹' V := hVt ▸ SCone.top_mem_tail 1
      rwa [mem_preimage, hx] at h1
    obtain ⟨K, hK⟩ := SCone.mem_nhds_top.mp (hV.mem_nhds htopV)
    refine ⟨K, Emb.trans ?_ (SCone.compl_tail_emb K)⟩
    refine emb_set_of_forall_mem (f := fun z : Z ↦ e (SCone.mk ⟨0, z⟩))
      (he.comp (SCone.isOpenEmbedding_mk.isEmbedding.comp
        (IsEmbedding.sigmaMk (σ := fun _ : ℕ ↦ Z) (i := 0)))) _ fun z hz ↦ ?_
    have h1 : (SCone.mk ⟨0, z⟩ : Cone Z) ∈ e ⁻¹' V := hK hz
    rw [hVt] at h1
    exact absurd (SCone.mk_mem_tail.mp h1) (by simp)

omit [TopologicalSpace Z] in
/-- A cone over a nonempty space is infinite. -/
theorem infinite [Nonempty Z] : Infinite (Cone Z) := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  exact Infinite.of_injective (fun n : ℕ ↦ (SCone.mk ⟨n, z⟩ : Cone Z)) fun n m h ↦
    congrArg Sigma.fst (SCone.mk_injective h)

/-- A cone over a nonempty space does not embed in a finite space. -/
theorem not_emb_finite [Nonempty Z] {Y : Type*} [TopologicalSpace Y] [Finite Y] :
    ¬ (Cone Z ≼ Y) := by
  rintro ⟨e, he⟩
  have := Cone.infinite (Z := Z)
  have hfin : Finite (Cone Z) := Finite.of_injective e he.injective
  exact not_finite (Cone Z)

/-- Countably many cones embedded in a space that is partitioned into finitely many open pieces:
all the cones embed in one of the pieces. -/
theorem omega_emb_fiber {T κ : Type*} [TopologicalSpace T] [Finite κ] (col : T → κ)
    (hcol : ∀ a, IsOpen (col ⁻¹' {a})) (h : (Σ _ : ℕ, Cone Z) ≼ T) :
    ∃ a, (Σ _ : ℕ, Cone Z) ≼ col ⁻¹' {a} := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber fun i : ℕ ↦ col (e ⟨i, SCone.top⟩)
  have hrange := Nat.orderEmbeddingOfSet_range ((fun i : ℕ ↦ col (e ⟨i, SCone.top⟩)) ⁻¹' {a})
  set ι := Nat.orderEmbeddingOfSet ((fun i : ℕ ↦ col (e ⟨i, SCone.top⟩)) ⁻¹' {a}) with hι
  have hmem : ∀ j, col (e ⟨ι j, SCone.top⟩) = a := fun j ↦ by
    have h1 : ι j ∈ (fun i : ℕ ↦ col (e ⟨i, SCone.top⟩)) ⁻¹' {a} := hrange ▸ mem_range_self j
    exact h1
  have hN : ∀ j, ∃ N, ∀ c ∈ (SCone.tail N : Set (Cone Z)), col (e ⟨ι j, c⟩) = a := by
    intro j
    have hcont : Continuous fun c : Cone Z ↦ e ⟨ι j, c⟩ := he.continuous.comp continuous_sigmaMk
    obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp
      (hcont.continuousAt.preimage_mem_nhds ((hcol a).mem_nhds (hmem j)))
    exact ⟨N, fun c hc ↦ hN hc⟩
  choose N hN using hN
  have hg : IsEmbedding fun p : Σ _ : ℕ, Cone Z ↦
      (⟨ι p.1, SCone.shift (X := fun _ ↦ Z) (N p.1) p.2⟩ : Σ _ : ℕ, Cone Z) :=
    (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ Cone Z) (τ := fun _ : ℕ ↦ Cone Z) (f₁ := ι)
      (f₂ := fun j ↦ SCone.shift (X := fun _ ↦ Z) (N j)) ι.injective).mpr
      fun j ↦ SCone.isEmbedding_shift (X := fun _ ↦ Z) (N j)
  refine ⟨a, emb_set_of_forall_mem (he.comp hg) _ ?_⟩
  rintro ⟨j, c⟩
  exact hN j _ (SCone.shift_mem_tail (X := fun _ ↦ Z) (N j) c)

/-- Countably many cones embedded in a finite disjoint sum embed in one summand. -/
theorem omega_emb_finite_sigma {κ : Type*} [Finite κ] {Y : κ → Type*} [∀ i, TopologicalSpace (Y i)]
    (h : (Σ _ : ℕ, Cone Z) ≼ Σ i, Y i) : ∃ i, (Σ _ : ℕ, Cone Z) ≼ Y i := by
  obtain ⟨a, ha⟩ := omega_emb_fiber (Sigma.fst : (Σ i, Y i) → κ)
    (fun a ↦ by rw [← range_sigmaMk]; exact isOpen_range_sigmaMk) h
  refine ⟨a, ha.trans ?_⟩
  rw [← range_sigmaMk]
  exact emb_of_range IsEmbedding.sigmaMk

/-- Countably many cones embedded in a sum embed in one summand. -/
theorem omega_emb_sum {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (h : (Σ _ : ℕ, Cone Z) ≼ S ⊕ S') : ((Σ _ : ℕ, Cone Z) ≼ S) ∨ ((Σ _ : ℕ, Cone Z) ≼ S') := by
  obtain ⟨a, ha⟩ := omega_emb_fiber (Sum.isLeft : S ⊕ S' → Bool)
    (fun a ↦ (isOpen_discrete ({a} : Set Bool)).preimage continuous_isLeft) h
  cases a
  · right
    have hr : (Sum.isLeft : S ⊕ S' → Bool) ⁻¹' {false} = range Sum.inr := by
      ext (s | s) <;> simp
    rw [hr] at ha
    exact ha.trans (emb_of_range IsOpenEmbedding.inr.isEmbedding)
  · left
    have hr : (Sum.isLeft : S ⊕ S' → Bool) ⁻¹' {true} = range Sum.inl := by
      ext (s | s) <;> simp
    rw [hr] at ha
    exact ha.trans (emb_of_range IsOpenEmbedding.inl.isEmbedding)

/-- Two cones embedded as a sum in a cone over blocks `Y n`: one of them embeds in a block. -/
theorem sum_emb_scone {Z' : Type u} [TopologicalSpace Z'] {Y : ℕ → Type u}
    [∀ n, TopologicalSpace (Y n)] (h : Cone Z ⊕ Cone Z' ≼ SCone Y) :
    (∃ n, Cone Z ≼ Y n) ∨ ∃ n, Cone Z' ≼ Y n := by
  obtain ⟨e, he⟩ := h
  have hblock : ∀ (W : Type u) [TopologicalSpace W] (f : Cone W → SCone Y), IsEmbedding f →
      f SCone.top ≠ SCone.top → ∃ n, Cone W ≼ Y n := by
    intro W _ f hf hne
    induction hx : f SCone.top using SCone.rec with
    | htop => exact absurd hx hne
    | hmk p =>
      have hemb : IsEmbedding fun y : Y p.1 ↦ (SCone.mk ⟨p.1, y⟩ : SCone Y) :=
        SCone.isOpenEmbedding_mk.isEmbedding.comp IsEmbedding.sigmaMk
      have hopen : IsOpen (range fun y : Y p.1 ↦ (SCone.mk ⟨p.1, y⟩ : SCone Y)) := by
        have h := SCone.isOpenEmbedding_mk.isOpenMap _ (isOpen_range_sigmaMk (σ := Y) (i := p.1))
        rwa [← range_comp] at h
      exact ⟨p.1, (emb_of_mem_open hf hopen (hx ▸ ⟨p.2, rfl⟩)).trans (emb_of_range hemb)⟩
  by_cases h1 : e (.inl SCone.top) = SCone.top
  · right
    refine hblock Z' (fun c ↦ e (.inr c)) (he.comp IsOpenEmbedding.inr.isEmbedding) fun h2 ↦ ?_
    exact Sum.inl_ne_inr (he.injective (h1.trans h2.symm))
  · left
    exact hblock Z (fun c ↦ e (.inl c)) (he.comp IsOpenEmbedding.inl.isEmbedding) h1

end Cone

/-- An embedding of a cone into a sum of a space and a cone over blocks sends the top point to the
top point, unless the cone embeds in the space or in a block. -/
theorem Cone.top_of_emb_sum_scone {Z S : Type u} [TopologicalSpace Z] [TopologicalSpace S]
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)] {f : Cone Z → S ⊕ SCone Y} (hf : IsEmbedding f)
    (h1 : ¬ (Cone Z ≼ S)) (h2 : ∀ n, ¬ (Cone Z ≼ Y n)) : f SCone.top = .inr SCone.top := by
  rcases hx : f SCone.top with s | c
  · exact absurd ((Cone.emb_of_mem_open hf isOpen_range_inl (hx ▸ mem_range_self s)).trans
      (emb_of_range IsOpenEmbedding.inl.isEmbedding)) h1
  · induction c using SCone.rec with
    | htop => rfl
    | hmk p =>
      have hemb : IsEmbedding fun y : Y p.1 ↦ (Sum.inr (SCone.mk ⟨p.1, y⟩) : S ⊕ SCone Y) :=
        IsOpenEmbedding.inr.isEmbedding.comp
          (SCone.isOpenEmbedding_mk.isEmbedding.comp IsEmbedding.sigmaMk)
      have hopen : IsOpen (range fun y : Y p.1 ↦ (Sum.inr (SCone.mk ⟨p.1, y⟩) : S ⊕ SCone Y)) := by
        have h := (IsOpenEmbedding.inr (X := S) (Y := SCone Y)).isOpenMap _
          (SCone.isOpenEmbedding_mk.isOpenMap _ (isOpen_range_sigmaMk (σ := Y) (i := p.1)))
        rwa [← range_comp, ← range_comp] at h
      exact absurd ((Cone.emb_of_mem_open hf hopen (hx ▸ ⟨p.2, rfl⟩)).trans (emb_of_range hemb))
        (h2 p.1)

/-- If a sum `D ⊕ Cone Z` is embedded in `S ⊕ SCone Y` so that the top point goes to the top point,
then `D` stays away from the top point: it embeds in `S` plus finitely many blocks. -/
theorem emb_away_of_top {D Z S : Type u} [TopologicalSpace D] [TopologicalSpace Z]
    [TopologicalSpace S] {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    {e : D ⊕ Cone Z → S ⊕ SCone Y} (he : IsEmbedding e)
    (htop : e (.inr SCone.top) = .inr SCone.top) : ∃ K, D ≼ S ⊕ Σ n : Fin K, Y n := by
  obtain ⟨V, hV, hVe⟩ := he.isInducing.isOpen_iff.mp
    (isOpen_range_inr (X := D) (Y := Cone Z))
  have htopV : (Sum.inr SCone.top : S ⊕ SCone Y) ∈ V := by
    have h1 : (Sum.inr SCone.top : D ⊕ Cone Z) ∈ e ⁻¹' V := hVe ▸ mem_range_self _
    rwa [mem_preimage, htop] at h1
  obtain ⟨K, hK⟩ := SCone.mem_nhds_top.mp
    ((hV.preimage continuous_inr).mem_nhds (show SCone.top ∈ Sum.inr ⁻¹' V from htopV))
  have hmap : IsEmbedding (Sum.map id (Subtype.val : ((SCone.tail K : Set (SCone Y))ᶜ : Set _) →
      SCone Y) : S ⊕ ((SCone.tail K : Set (SCone Y))ᶜ : Set _) → S ⊕ SCone Y) :=
    isEmbedding_sumMap IsEmbedding.id IsEmbedding.subtypeVal
  refine ⟨K, ((emb_set_of_forall_mem (he.comp IsOpenEmbedding.inl.isEmbedding) _ ?_).trans
    (emb_of_range hmap)).trans (Emb.sum (Emb.refl S) (SCone.compl_tail_emb K))⟩
  intro d
  have hd : e (.inl d) ∉ V := fun h ↦ by
    have h1 : (Sum.inl d : D ⊕ Cone Z) ∈ range Sum.inr := hVe ▸ h
    obtain ⟨c, hc⟩ := h1
    exact Sum.inr_ne_inl hc
  rcases hx : e (.inl d) with s | c
  · exact ⟨.inl s, hx.symm⟩
  · have hc : c ∉ SCone.tail K := fun h ↦ hd (hx ▸ hK h)
    exact ⟨.inr ⟨c, hc⟩, hx.symm⟩

/-- Two copies of a space embed in countably many copies. -/
theorem sum_self_emb_sigma_nat {X : Type*} [TopologicalSpace X] : X ⊕ X ≼ Σ _ : ℕ, X :=
  sum_emb_sigma_nat emb_sigma_nat_self emb_sigma_nat_self

/-- An infinite space does not embed in a finite one. -/
theorem not_emb_finite_of_infinite {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Infinite X] [Finite Y] : ¬ (X ≼ Y) := by
  rintro ⟨e, he⟩
  have hfin : Finite X := Finite.of_injective e he.injective
  exact not_finite X

end Funktor.Open.P58
