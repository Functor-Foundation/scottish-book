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
import FormalConjectures.ScottishBook.«58»
import Funktor.Open.P58.Dich

/-!
# The capacity lemma (towards Scottish Book Problem 58, part (b))

Let `T` be a space with a point `t` such that every neighbourhood of `t` contains a copy of `T`
with the same top point (`Homog T t`; cones have this property, `Cone.homog`). `Cap T X k` says
that `X` contains `k` separated copies of `T`, i.e. the sum of `k` copies of `T` embeds in `X`.

`exists_strictly_between`: let `C` be a scattered `T₁` space with a basis of clopen sets and
`B ≼ C`. If `B` contains `m` but not `m + 1` separated copies of `T`, and `C` contains `m + 2`,
then some subspace `E` of `C` lies strictly between: `B ≼ E`, `E ⋠ B`, `C ⋠ E`.

Consequently (`not_cap_of_cover`) if no subspace of `C` lies strictly between `B` and `C`, the
number of separated copies of `T` grows at most by one from `B` to `C`.

The space `E` is the image of `B` together with a small clopen neighbourhood `N` of a point `y`
which is *heavy* (every neighbourhood contains a copy of `T`), is not the top of one of the `m`
copies in `B`, and is the only heavy point of `N`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

section capacity

variable {T X Y B C : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace C]

/-- Every neighbourhood of `t` contains a copy of `T` with the same top point `t`. -/
def Homog (T : Type*) [TopologicalSpace T] (t : T) : Prop :=
  ∀ V ∈ 𝓝 t, ∃ h : T → T, IsEmbedding h ∧ h t = t ∧ ∀ x, h x ∈ V

/-- `X` contains `k` separated copies of `T`. -/
def Cap (T : Type*) [TopologicalSpace T] (X : Type*) [TopologicalSpace X] (k : ℕ) : Prop :=
  (Σ _ : Fin k, T) ≼ X

/-- Every neighbourhood of `x` contains a copy of `T`. -/
def Heavy (T : Type*) [TopologicalSpace T] {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, T ≼ U

/-- Every nonempty subset has a relatively isolated point. -/
def Scattered (C : Type*) [TopologicalSpace C] : Prop :=
  ∀ S : Set C, S.Nonempty → ∃ x ∈ S, ∃ U ∈ 𝓝 x, U ∩ S = {x}

theorem Cap.mono {k : ℕ} (h : Cap T X k) (h' : X ≼ Y) : Cap T Y k := Emb.trans h h'

/-- The top of a copy of `T` is heavy. -/
theorem heavy_top {t : T} (ht : Homog T t) {e : T → X} (he : IsEmbedding e) :
    Heavy T (e t) := by
  intro U hU
  obtain ⟨h, hh, -, hV⟩ := ht (e ⁻¹' U) (he.continuous.continuousAt hU)
  exact emb_set_of_forall_mem (he.comp hh) U fun x ↦ hV x

/-- Separated copies whose tops lie in an open set can be shrunk into the open set. -/
theorem shrink {ι : Type*} {t : T} (ht : Homog T t) {g : (Σ _ : ι, T) → X}
    (hg : IsEmbedding g) {O : Set X} (hO : IsOpen O) (h : ∀ i, g ⟨i, t⟩ ∈ O) :
    (Σ _ : ι, T) ≼ O := by
  have hV : ∀ i, (fun x ↦ g ⟨i, x⟩) ⁻¹' O ∈ 𝓝 t := fun i ↦
    (hg.continuous.comp continuous_sigmaMk).continuousAt (hO.mem_nhds (h i))
  choose hh hemb _ hmem using fun i ↦ ht _ (hV i)
  refine emb_set_of_forall_mem (f := g ∘ Sigma.map id hh)
    (hg.comp ((isEmbedding_sigmaMap (σ := fun _ : ι ↦ T) (τ := fun _ : ι ↦ T)
      Function.injective_id).mpr hemb)) O ?_
  rintro ⟨i, x⟩
  exact hmem i x

/-- `k + 1` copies are `k` copies and one more. -/
theorem fin_succ_emb_sum (T : Type*) [TopologicalSpace T] (k : ℕ) :
    (Σ _ : Fin (k + 1), T) ≼ (Σ _ : Fin k, T) ⊕ T := by
  let F : (Σ _ : Fin (k + 1), T) → (Σ _ : Fin k, T) ⊕ T := fun p ↦
    Fin.lastCases (motive := fun _ ↦ (Σ _ : Fin k, T) ⊕ T) (Sum.inr p.2)
      (fun j ↦ Sum.inl ⟨j, p.2⟩) p.1
  let G : (Σ _ : Fin k, T) ⊕ T → (Σ _ : Fin (k + 1), T) :=
    Sum.elim (fun q ↦ ⟨Fin.castSucc q.1, q.2⟩) (fun x ↦ ⟨Fin.last k, x⟩)
  have hF : Continuous F := by
    refine continuous_sigma fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have : (fun x : T ↦ F ⟨Fin.last k, x⟩) = fun x ↦ Sum.inr x := by
        funext x
        simp [F]
      rw [this]
      exact continuous_inr
    · have : (fun x : T ↦ F ⟨Fin.castSucc j, x⟩) = fun x ↦ Sum.inl ⟨j, x⟩ := by
        funext x
        simp [F]
      rw [this]
      exact continuous_inl.comp continuous_sigmaMk
  have hG : Continuous G :=
    Continuous.sumElim
      (continuous_sigma fun j ↦
        continuous_sigmaMk (σ := fun _ : Fin (k + 1) ↦ T) (i := Fin.castSucc j))
      (continuous_sigmaMk (σ := fun _ : Fin (k + 1) ↦ T) (i := Fin.last k))
  have hGF : Function.LeftInverse G F := by
    rintro ⟨i, x⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [F, G]
    · simp [F, G]
  exact ⟨F, hGF.isEmbedding hG hF⟩

theorem Cone.homog (Z : Type*) [TopologicalSpace Z] : Homog (Cone Z) SCone.top := by
  intro V hV
  obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp hV
  exact ⟨SCone.shift (X := fun _ ↦ Z) N, SCone.isEmbedding_shift (X := fun _ ↦ Z) N, rfl,
    fun x ↦ hN (SCone.shift_mem_tail (X := fun _ ↦ Z) N x)⟩

/-- **A space strictly between.** -/
theorem exists_strictly_between {t : T} (ht : Homog T t) [T1Space C] (hsc : Scattered C)
    (hzd : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hBC : B ≼ C) {m : ℕ} (hm : Cap T B m) (hm' : ¬ Cap T B (m + 1))
    (hC : Cap T C (m + 2)) : ∃ E : Set C, (B ≼ E) ∧ ¬ (E ≼ B) ∧ ¬ (C ≼ E) := by
  obtain ⟨f, hf⟩ := hBC
  obtain ⟨g, hg⟩ := hm
  obtain ⟨c, hc⟩ := hC
  -- the tops of the copies in `B`
  obtain ⟨p, hp⟩ : ∃ p : Fin m → C, p = fun i ↦ f (g ⟨i, t⟩) := ⟨_, rfl⟩
  have hPcl : IsClosed (range p) := (finite_range p).isClosed
  -- the tops of the copies in `C` are heavy
  have hq : ∀ j : Fin (m + 2), Heavy T (c ⟨j, t⟩) := fun j ↦
    heavy_top ht (e := fun x ↦ c ⟨j, x⟩) (hc.comp IsEmbedding.sigmaMk)
  -- some heavy point is not among the tops of the copies in `B`
  have hne : ({x : C | Heavy T x} \ range p).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hall : ∀ j : Fin (m + 2), ∃ i : Fin m, p i = c ⟨j, t⟩ := by
      intro j
      by_contra hj
      have : c ⟨j, t⟩ ∈ ({x : C | Heavy T x} \ range p) := ⟨hq j, fun ⟨i, hi⟩ ↦ hj ⟨i, hi⟩⟩
      rw [hcon] at this
      exact this
    choose φ hφ using hall
    have hinj : Function.Injective φ := by
      intro j j' hjj'
      have h1 : c ⟨j, t⟩ = c ⟨j', t⟩ := by rw [← hφ j, ← hφ j', hjj']
      exact (Sigma.mk.inj_iff.mp (hc.injective h1)).1
    have := Fintype.card_le_of_injective φ hinj
    simp at this
  obtain ⟨y, ⟨hyH, hyP⟩, U, hU, hUS⟩ := hsc _ hne
  obtain ⟨N, hNcl, hyN, hNU⟩ :=
    hzd y (U ∩ (range p)ᶜ) (inter_mem hU (hPcl.isOpen_compl.mem_nhds hyP))
  have hNH : ∀ x ∈ N, Heavy T x → x = y := by
    intro x hx hxH
    have : x ∈ U ∩ ({x : C | Heavy T x} \ range p) := ⟨(hNU hx).1, hxH, (hNU hx).2⟩
    rw [hUS] at this
    exact this
  have hpN : ∀ i, f (g ⟨i, t⟩) ∉ N := fun i hi ↦ (hNU hi).2 ⟨i, by rw [hp]⟩
  have hN' : IsClopen (Subtype.val ⁻¹' N : Set ↥(range f ∪ N)) :=
    hNcl.preimage continuous_subtype_val
  refine ⟨range f ∪ N, emb_set_of_forall_mem hf _ fun b ↦ Or.inl ⟨b, rfl⟩, ?_, ?_⟩
  · -- `E` contains `m + 1` separated copies
    intro hEB
    have h1 : (Σ _ : Fin m, T) ≼
        ((Subtype.val ⁻¹' N : Set ↥(range f ∪ N))ᶜ : Set ↥(range f ∪ N)) :=
      shrink ht (g := Set.codRestrict (f ∘ g) (range f ∪ N) fun q ↦ Or.inl ⟨g q, rfl⟩)
        ((hf.comp hg).codRestrict _ _) hN'.compl.isOpen fun i ↦ hpN i
    have h2 : T ≼ (Subtype.val ⁻¹' N : Set ↥(range f ∪ N)) := by
      obtain ⟨k, hk⟩ := hyH N (hNcl.isOpen.mem_nhds hyN)
      exact emb_set_of_forall_mem
        (f := Set.codRestrict (Subtype.val ∘ k) (range f ∪ N) fun x ↦ Or.inr (k x).2)
        ((IsEmbedding.subtypeVal.comp hk).codRestrict _ _) _ fun x ↦ (k x).2
    have h3 : Cap T ↥(range f ∪ N) (m + 1) :=
      (fin_succ_emb_sum T m).trans (((Emb.sum h1 h2).trans
        (Emb.of_homeomorph (Homeomorph.sumComm _ _))).trans (sum_emb_of_isClopen hN'))
    exact hm' (h3.trans hEB)
  · -- `E` does not contain `m + 2` separated copies
    intro hCE
    obtain ⟨g₂, hg₂⟩ : Cap T ↥(range f ∪ N) (m + 2) := Emb.trans ⟨c, hc⟩ hCE
    have hheavy : ∀ j : Fin (m + 2), Heavy T (g₂ ⟨j, t⟩).1 := fun j ↦
      heavy_top ht (e := fun x ↦ (g₂ ⟨j, x⟩).1)
        (IsEmbedding.subtypeVal.comp (hg₂.comp IsEmbedding.sigmaMk))
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 2), ∀ j, j ≠ j₀ → (g₂ ⟨j, t⟩).1 ∉ N := by
      by_cases h : ∃ j, (g₂ ⟨j, t⟩).1 ∈ N
      · obtain ⟨j₀, h₀⟩ := h
        refine ⟨j₀, fun j hj hjN ↦ hj ?_⟩
        have e1 := hNH _ hjN (hheavy j)
        have e2 := hNH _ h₀ (hheavy j₀)
        exact (Sigma.mk.inj_iff.mp (hg₂.injective (Subtype.ext (e1.trans e2.symm)))).1
      · exact ⟨0, fun j _ hjN ↦ h ⟨j, hjN⟩⟩
    have h1 : (Σ _ : Fin (m + 1), T) ≼
        ((Subtype.val ⁻¹' N : Set ↥(range f ∪ N))ᶜ : Set ↥(range f ∪ N)) :=
      shrink ht (g := g₂ ∘ Sigma.map j₀.succAbove fun _ x ↦ x)
        (hg₂.comp ((isEmbedding_sigmaMap (σ := fun _ : Fin (m + 1) ↦ T)
          (τ := fun _ : Fin (m + 2) ↦ T) Fin.succAbove_right_injective).mpr
            fun _ ↦ IsEmbedding.id)) hN'.compl.isOpen fun i ↦ hj₀ _ (Fin.succAbove_ne j₀ i)
    have h2 : ((Subtype.val ⁻¹' N : Set ↥(range f ∪ N))ᶜ : Set ↥(range f ∪ N)) ≼ B :=
      (emb_set_of_forall_mem (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (range f)
        fun e ↦ e.1.2.resolve_right e.2).trans (emb_of_range hf)
    exact hm' (h1.trans h2)

/-- **The capacity lemma.** If no subspace of `C` lies strictly between `B` and `C`, and `B`
contains `m` but not `m + 1` separated copies of `T`, then `C` does not contain `m + 2`. -/
theorem not_cap_of_cover {t : T} (ht : Homog T t) [T1Space C] (hsc : Scattered C)
    (hzd : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hBC : B ≼ C) (hcov : ∀ E : Set C, B ≼ E → (E ≼ B) ∨ (C ≼ E)) {m : ℕ} (hm : Cap T B m)
    (hm' : ¬ Cap T B (m + 1)) : ¬ Cap T C (m + 2) := by
  intro hC
  obtain ⟨E, h1, h2, h3⟩ := exists_strictly_between ht hsc hzd hBC hm hm' hC
  exact (hcov E h1).elim h2 h3

end capacity

section reals

open ScottishBook58

variable {T : Type*} [TopologicalSpace T]

/-- For sets of reals with `B p C`, no subspace of `C` lies strictly between `B` and `C`. -/
theorem cover_of_precedes {B C : Set ℝ} (h : Precedes B C) (E : Set C) (hBE : B ≼ E) :
    (E ≼ B) ∨ (C ≼ E) := by
  obtain ⟨-, hno⟩ := h
  by_contra hcon
  rw [not_or] at hcon
  have hφ : IsEmbedding (fun e : E ↦ (e.1.1 : ℝ)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have e1 : E ≼ range (fun e : E ↦ (e.1.1 : ℝ)) := Emb.of_homeomorph hφ.toHomeomorph
  have e2 : range (fun e : E ↦ (e.1.1 : ℝ)) ≼ E := emb_of_range hφ
  have e3 : range (fun e : E ↦ (e.1.1 : ℝ)) ≼ C := e2.trans (emb_subtype E)
  refine hno ⟨_, ⟨hBE.trans e1, fun h' ↦ hcon.1 (e1.trans h')⟩, ⟨e3, fun h' ↦ hcon.2 ?_⟩⟩
  have h'' : C ≼ range (fun e : E ↦ (e.1.1 : ℝ)) := h'
  exact h''.trans e2

/-- **The capacity lemma for the relation "precedes" of Problem 58.** Let `B p C` for sets of
reals, where `C` is scattered and has a basis of clopen sets. If `B` contains `m` but not `m + 1`
separated copies of `T`, then `C` does not contain `m + 2`. -/
theorem not_cap_of_precedes {t : T} (ht : Homog T t) {B C : Set ℝ} (hsc : Scattered C)
    (hzd : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (h : Precedes B C) {m : ℕ} (hm : Cap T B m) (hm' : ¬ Cap T B (m + 1)) :
    ¬ Cap T C (m + 2) :=
  not_cap_of_cover ht hsc hzd h.1.1 (cover_of_precedes h) hm hm'

end reals

end Funktor.Open.P58
