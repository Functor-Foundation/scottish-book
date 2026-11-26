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
import Funktor.Open.P58.Primes

/-!
# Part (b) of Scottish Book Problem 58 has no solution below a term space

The levels `lev n` are the families of spaces obtained from the one-point family by applying the
extension `Ext` of `Exact.lean` `n` times. All the hypotheses of `no_chain_of_normalForm`
(`NormalForm.lean`) hold for them (`lev_good`, `lev_scattered`), so that theorem becomes
unconditional for sets `C` that embed in a normal form of some level (`no_chain_level`). Every
term space `Tm.space t` (`Terms.lean`: the spaces built from a point by cones, countable sums and
finite sums) embeds in such a normal form (`atLevel_term`). Hence:

* `no_chain_of_term`: if `A p B p C` are sets of reals and `C` embeds in a term space, then there
  is no sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of reals with `Aₙ < C` for all `n`. In particular
  part (b) of the problem has no solution in which `C` embeds in a term space.

No theorem of the literature is assumed here.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58

universe u

section scattered

theorem Scattered.of_emb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≼ Y)
    (hY : Scattered Y) : Scattered X := by
  obtain ⟨f, hf⟩ := h
  intro S hS
  obtain ⟨_, ⟨x, hx, rfl⟩, U, hU, hUS⟩ := hY (f '' S) (hS.image f)
  refine ⟨x, hx, f ⁻¹' U, hf.continuous.continuousAt hU, ?_⟩
  ext z
  constructor
  · rintro ⟨hzU, hzS⟩
    have hz : f z ∈ U ∩ f '' S := ⟨hzU, z, hzS, rfl⟩
    rw [hUS] at hz
    exact hf.injective hz
  · rintro rfl
    exact ⟨show f z ∈ U from mem_of_mem_nhds hU, hx⟩

theorem Scattered.sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, Scattered (X i)) : Scattered (Σ i, X i) := by
  rintro S ⟨⟨i, a⟩, ha⟩
  obtain ⟨x, hx, U, hU, hUS⟩ := h i (Sigma.mk i ⁻¹' S) ⟨a, ha⟩
  refine ⟨⟨i, x⟩, hx, Sigma.mk i '' U, isOpenMap_sigmaMk.image_mem_nhds hU, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hzS⟩
    have hu' : u ∈ U ∩ Sigma.mk i ⁻¹' S := ⟨hu, hzS⟩
    rw [hUS] at hu'
    rw [mem_singleton_iff.mp hu']
    rfl
  · rintro rfl
    exact ⟨⟨x, mem_of_mem_nhds hU, rfl⟩, hx⟩

theorem SCone.scattered {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    (h : ∀ n, Scattered (X n)) : Scattered (SCone X) := by
  intro S hS
  by_cases hmk : ∃ p, SCone.mk p ∈ S
  · obtain ⟨q, hq, U, hU, hUS⟩ := Scattered.sigma h (SCone.mk ⁻¹' S) hmk
    refine ⟨SCone.mk q, hq, SCone.mk '' U,
      SCone.isOpenEmbedding_mk.isOpenMap.image_mem_nhds hU, ?_⟩
    ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hzS⟩
      have hu' : u ∈ U ∩ SCone.mk ⁻¹' S := ⟨hu, hzS⟩
      rw [hUS] at hu'
      rw [mem_singleton_iff.mp hu']
      rfl
    · rintro rfl
      exact ⟨⟨q, mem_of_mem_nhds hU, rfl⟩, hq⟩
  · have hall : ∀ c ∈ S, c = SCone.top := by
      intro c hc
      induction c using SCone.rec with
      | htop => rfl
      | hmk p => exact absurd ⟨p, hc⟩ hmk
    obtain ⟨c, hc⟩ := hS
    have htop : SCone.top ∈ S := hall c hc ▸ hc
    refine ⟨SCone.top, htop, univ, univ_mem, ?_⟩
    ext z
    exact ⟨fun hz ↦ hall z hz.2,
      fun hz ↦ ⟨mem_univ _, by rw [mem_singleton_iff.mp hz]; exact htop⟩⟩

theorem scattered_pt : Scattered Pt := by
  rintro S ⟨x, hx⟩
  refine ⟨x, hx, univ, univ_mem, ?_⟩
  ext z
  exact ⟨fun _ ↦ Subsingleton.elim z x,
    fun hz ↦ ⟨mem_univ _, by rw [mem_singleton_iff.mp hz]; exact hx⟩⟩

end scattered

section levels

/-- A finite family of topological spaces. -/
structure Fam where
  /-- The index type. -/
  ι : Type
  /-- The spaces. -/
  P : ι → Type
  [top : ∀ i, TopologicalSpace (P i)]
  [fin : Finite ι]

attribute [instance] Fam.top Fam.fin

/-- The extended family (`Ext`). -/
def Fam.ext (F : Fam) : Fam where
  ι := F.ι ⊕ Set (F.ι × Bool)
  P := Ext F.P

/-- The levels: the one-point family and its iterated extensions. -/
def lev : ℕ → Fam
  | 0 => ⟨Unit, fun _ ↦ Pt⟩
  | n + 1 => (lev n).ext

theorem lev_good : ∀ n, Good (lev n).P n
  | 0 => good_pt
  | n + 1 => (lev_good n).ext

theorem scattered_mem {ι : Type} {P : ι → Type} [∀ i, TopologicalSpace (P i)]
    (h : ∀ i, Scattered (P i)) : ∀ m, Scattered (Mem P m)
  | (i, false) => h i
  | (i, true) => Scattered.sigma fun _ ↦ h i

theorem lev_scattered : ∀ n i, Scattered ((lev n).P i)
  | 0, _ => scattered_pt
  | n + 1, .inl i => lev_scattered n i
  | n + 1, .inr D => SCone.scattered (X := fun _ ↦ Σ m : D, Mem (lev n).P m.1) fun _ ↦
      Scattered.sigma fun m ↦ scattered_mem (lev_scattered n) m.1

/-- **Finitely many classes below a set that embeds in a normal form of some level.** -/
theorem exists_equiv_pair_level (n : ℕ) (β : (lev n).ι → Option ℕ) {A B C : Set ℝ}
    (hAB : Precedes A B) (hBC : Precedes B C) (hC : C ≼ NF (lev n).P β)
    (Es : ℕ → Set ℝ) (hE : ∀ k, (A ≼ Es k) ∧ (Es k ≼ C)) :
    ∃ i j, i < j ∧ (Es i ≼ Es j) ∧ (Es j ≼ Es i) := by
  have hg := lev_good n
  have := Fintype.ofFinite (lev n).ι
  have := hg.t1
  choose t ht using hg.homog
  have hsub : ∀ S : Set (NF (lev n).P β), IsNF (lev n).P S :=
    IsNF.of_subset_sigma (B := fun p : {p : (lev n).ι × ℕ // okSlot β p} ↦ (lev n).P p.1.1)
      fun p S ↦ hg.sub p.1.1 S
  have hzdN : ZD (NF (lev n).P β) := ZD.sigma fun p ↦ hg.zd p.1.1
  have hscN : Scattered (NF (lev n).P β) := Scattered.sigma fun p ↦ lev_scattered n p.1.1
  have hBC' : B ≼ C := hBC.1.1
  have hNF : ∀ E : Set C, ∃ β' : (lev n).ι → Option ℕ,
      (E ≼ NF (lev n).P β') ∧ (NF (lev n).P β' ≼ E) := by
    intro E
    obtain ⟨f, hf⟩ := hC
    have hg' : IsEmbedding (fun e : E ↦ f e.1) := hf.comp IsEmbedding.subtypeVal
    exact ((hsub (range fun e : E ↦ f e.1)).congr (emb_of_range hg')
      (Emb.of_homeomorph hg'.toHomeomorph)).exists_nf
  exact exists_equiv_pair_of_normalForm (lev n).P t ht (fun i ↦ hg.zd i) hg.one
    (Scattered.of_emb (hBC'.trans hC) hscN) (ZD.of_emb (hBC'.trans hC) hzdN)
    (Scattered.of_emb hC hscN) (ZD.of_emb hC hzdN) hAB hBC hNF Es hE

/-- **No infinite chain below a set that embeds in a normal form of some level.** -/
theorem no_chain_level (n : ℕ) (β : (lev n).ι → Option ℕ) {A B C : Set ℝ}
    (hAB : Precedes A B) (hBC : Precedes B C) (hC : C ≼ NF (lev n).P β) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C :=
  no_chain_of_pairs (exists_equiv_pair_level n β hAB hBC hC)

/-- `X` embeds in a normal form of level `n`. -/
def AtLevel (n : ℕ) (X : Type) [TopologicalSpace X] : Prop := ∃ β, X ≼ NF (lev n).P β

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}

theorem AtLevel.of_isNF (h : IsNF (lev n).P Y) (e : X ≼ Y) : AtLevel n X := by
  obtain ⟨β, h1, -⟩ := h.exists_nf
  exact ⟨β, e.trans h1⟩

theorem AtLevel.succ (h : AtLevel n X) : AtLevel (n + 1) X := by
  obtain ⟨β, e⟩ := h
  exact AtLevel.of_isNF (n := n + 1) ((isNF_nf (P := (lev n).P) β).map Sum.inl fun i ↦
    ⟨Emb.refl ((lev n).P i), Emb.refl ((lev n).P i)⟩) e

theorem AtLevel.mono (h : AtLevel n X) (hnm : n ≤ m) : AtLevel m X := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ

/-- Every term space embeds in a normal form of some level. -/
theorem atLevel_term : ∀ t : Tm, ∃ n, AtLevel n t.space
  | .zero => ⟨0, fun _ ↦ some 0,
      show PEmpty.{1} ≼ _ from ⟨fun x ↦ x.elim, IsEmbedding.of_subsingleton _⟩⟩
  | .pt => ⟨0, AtLevel.of_isNF (n := 0) (IsNF.prime (P := fun _ : Unit ↦ Pt) ()) (Emb.refl Pt)⟩
  | .cone t => by
    obtain ⟨n, β, e⟩ := atLevel_term t
    have hfin : FinEmb (NF (lev n).P β)
        (Σ m : (univ : Set ((lev n).ι × Bool)), Mem (lev n).P m.1) :=
      (isNF_nf (P := (lev n).P) β).finEmb_members univ fun _ _ ↦ mem_univ _
    have h1 : Cone t.space ≼ Cone (NF (lev n).P β) :=
      SCone.emb_of_blocks (X := fun _ ↦ t.space) (Y := fun _ ↦ NF (lev n).P β) fun _ ↦ e
    have h2 : Cone (NF (lev n).P β) ≼
        Cone (Σ m : (univ : Set ((lev n).ι × Bool)), Mem (lev n).P m.1) :=
      Cone.emb_cone_iff.mpr (.inr hfin)
    exact ⟨n + 1, AtLevel.of_isNF (n := n + 1)
      (IsNF.prime (P := Ext (lev n).P) (Sum.inr univ)) (h1.trans h2)⟩
  | .om t => by
    obtain ⟨n, β, e⟩ := atLevel_term t
    exact ⟨n, AtLevel.of_isNF (n := n)
      (IsNF.sigma (κ := ℕ) fun _ ↦ isNF_nf (P := (lev n).P) β)
      (show (Σ _ : ℕ, t.space) ≼ _ from Emb.sigma' fun _ ↦ e)⟩
  | .sum t s => by
    obtain ⟨n, hn⟩ := atLevel_term t
    obtain ⟨m, hm⟩ := atLevel_term s
    obtain ⟨β, e⟩ := hn.mono (le_max_left n m)
    obtain ⟨β', e'⟩ := hm.mono (le_max_right n m)
    exact ⟨max n m, AtLevel.of_isNF (n := max n m)
      ((isNF_nf (P := (lev (max n m)).P) β).sum (isNF_nf β'))
      (show t.space ⊕ s.space ≼ _ from Emb.sum e e')⟩

/-- **Part (b) of Problem 58 has no solution below a term space.** If `A p B p C` are sets of
reals and `C` embeds in the space of a term (a space built from a point by cones, countable sums
and finite sums), then there is no sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of reals with
`Aₙ < C` for all `n`. -/
theorem no_chain_of_term {A B C : Set ℝ} (hAB : Precedes A B) (hBC : Precedes B C) (t : Tm)
    (hC : C ≼ t.space) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C := by
  obtain ⟨n, β, e⟩ := atLevel_term t
  exact no_chain_level n β hAB hBC (hC.trans e)

/-- **Finitely many classes below a term space.** If `A p B p C` are sets of reals and `C` embeds
in a term space, then every sequence of sets of reals between `A` and `C` contains two mutually
embeddable members. -/
theorem exists_equiv_pair_of_term {A B C : Set ℝ} (hAB : Precedes A B) (hBC : Precedes B C)
    (t : Tm) (hC : C ≼ t.space) (Es : ℕ → Set ℝ) (hE : ∀ k, (A ≼ Es k) ∧ (Es k ≼ C)) :
    ∃ i j, i < j ∧ (Es i ≼ Es j) ∧ (Es j ≼ Es i) := by
  obtain ⟨n, β, e⟩ := atLevel_term t
  exact exists_equiv_pair_level n β hAB hBC (hC.trans e) Es hE

end levels

end Funktor.Open.P58
