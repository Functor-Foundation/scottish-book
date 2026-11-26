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
import Funktor.Open.P58.ModSmall
import Funktor.Open.P58.Levels
import Funktor.Open.P58.NotScattered
import Funktor.Open.P58.FlatSum

/-!
# Good families modulo small spaces (towards Scottish Book Problem 58, part (b))

Continuation of `ModSmall.lean`. For a package `K : SmallPkg` of small spaces:

* `SmallPkg.Good`: the properties of a finite family of primes used in the counting argument:
  `T₁`, bases of clopen sets, scattered, every prime contains `L` and absorbs small spaces, the
  family contains copies of `L` and of `SCone Q`, every prime either embeds in `L` (a *flat* prime)
  or has a point with `Homog` and does not contain two separated copies of itself (a *proper*
  prime), and every subspace of a prime is in normal form modulo small spaces.
* `SmallPkg.Good.ext`: the properties pass to the extended family `ExtN`.
* `SmallPkg.good_base`: the family `{L, SCone Q}` is good, for a regular package
  (`SmallPkg.Regular`).
* `SmallPkg.lev`, `SmallPkg.lev_good`: the levels.
* `SmallPkg.Good.flat_nf`: a space in normal form over a good family is mutually embeddable with
  `Flat k ⊕ NF S β`, where `S` is the family of proper primes and `Flat k` is empty or `L`.
* `SmallPkg.Good.no_chain`: for sets of reals `A p B p C` such that every subspace of `C`
  containing a copy of `A` is in normal form over a good family, there is no sequence
  `A = A₀ < A₁ < ⋯` below `C`.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58

section members

variable {ι : Type} {P : ι → Type} [∀ i, TopologicalSpace (P i)]

theorem t1_mem (h : ∀ i, T1Space (P i)) : ∀ m, T1Space (Mem P m)
  | (i, false) => h i
  | (i, true) => by
    have := h i
    exact t1Space_sigma (X := fun _ : ℕ ↦ P i)

theorem zd_mem (h : ∀ i, ZD (P i)) : ∀ m, ZD (Mem P m)
  | (i, false) => h i
  | (i, true) => ZD.sigma fun _ ↦ h i

end members

namespace SmallPkg

variable (K : SmallPkg)

section good

variable {ι : Type}

/-- The properties of a family of primes used in the counting argument modulo small spaces. -/
structure Good (P : ι → Type) [∀ i, TopologicalSpace (P i)] : Prop where
  t1 : ∀ i, T1Space (P i)
  zd : ∀ i, ZD (P i)
  sc : ∀ i, Scattered (P i)
  embL : ∀ i, K.L ≼ P i
  absorbs : K.Absorbs P
  hasL : ∃ i, (P i ≼ K.L) ∧ (K.L ≼ P i)
  hasQ : ∃ i, (P i ≼ SCone K.Q) ∧ (SCone K.Q ≼ P i)
  proper : ∀ i, (P i ≼ K.L) ∨ ((∃ t : P i, Homog (P i) t) ∧ ¬ Cap (P i) (P i) 2)
  sub : ∀ i (S : Set (P i)), K.IsNFs P S

variable {K} {P : ι → Type} [∀ i, TopologicalSpace (P i)]

theorem Good.embL_mem (h : K.Good P) : ∀ m, K.L ≼ Mem P m
  | (i, false) => h.embL i
  | (i, true) => (h.embL i).trans emb_sigma_nat_self

theorem Good.scattered_sum (h : K.Good P) (D : Set (ι × Bool)) :
    Scattered (Σ m : D, Mem P m.1) :=
  Scattered.sigma fun m ↦ scattered_mem h.sc m.1

/-- **The properties pass to the extended family.** -/
theorem Good.ext [Finite ι] (h : K.Good P) : K.Good (ExtN P) where
  t1 := by
    rintro (i | D)
    · exact h.t1 i
    · have := fun m : D.1 ↦ t1_mem h.t1 m.1
      have := t1Space_sigma (X := fun m : D.1 ↦ Mem P m.1)
      exact SCone.t1Space (X := fun _ ↦ Σ m : D.1, Mem P m.1)
  zd := by
    rintro (i | D)
    · exact h.zd i
    · exact SCone.zd (X := fun _ ↦ Σ m : D.1, Mem P m.1) fun _ ↦
        ZD.sigma fun m ↦ zd_mem h.zd m.1
  sc := by
    rintro (i | D)
    · exact h.sc i
    · exact SCone.scattered (X := fun _ ↦ Σ m : D.1, Mem P m.1) fun _ ↦ h.scattered_sum D.1
  embL := by
    rintro (i | ⟨D, m₀, hm₀⟩)
    · exact h.embL i
    · exact (((h.embL_mem m₀).trans (mem_emb_sigma D ⟨m₀, hm₀⟩)).trans emb_sigma_nat_self).trans
        (emb_sigma_scone (X := fun _ ↦ Σ m : D, Mem P m.1))
  absorbs := ExtN.absorbs h.absorbs
  hasL := by
    obtain ⟨i, hi⟩ := h.hasL
    exact ⟨.inl i, hi⟩
  hasQ := by
    obtain ⟨i, hi⟩ := h.hasQ
    exact ⟨.inl i, hi⟩
  proper := by
    rintro (i | D)
    · exact h.proper i
    · exact Or.inr ⟨⟨SCone.top, Cone.homog _⟩,
        Cone.not_cap_two (Cone.not_emb_of_scattered (h.scattered_sum D.1))⟩
  sub := ExtN.isNFs_subset h.absorbs h.hasL h.hasQ h.sub

end good

section base

/-- The base family: `L` and `SCone Q`. -/
def Base : Bool → Type
  | false => K.L
  | true => SCone K.Q

instance : ∀ b, TopologicalSpace (K.Base b)
  | false => inferInstanceAs (TopologicalSpace K.L)
  | true => inferInstanceAs (TopologicalSpace (SCone K.Q))

/-- Regularity of a package: separation properties of the base spaces, the blocks of the second
base space increase, and the two base spaces are strictly ordered. -/
structure Regular : Prop where
  t1_L : T1Space K.L
  zd_L : ZD K.L
  sc_L : Scattered K.L
  t1_Q : ∀ n, T1Space (K.Q n)
  zd_Q : ∀ n, ZD (K.Q n)
  sc_Q : ∀ n, Scattered (K.Q n)
  Q_mono : ∀ n, K.Q n ≼ K.Q (n + 1)
  L_emb : K.L ≼ SCone K.Q
  not_emb : ¬ (SCone K.Q ≼ K.L)

variable {K}

theorem Regular.Q_emb_add (hR : K.Regular) (n : ℕ) : ∀ N, K.Q n ≼ K.Q (n + N)
  | 0 => Emb.refl _
  | N + 1 => (hR.Q_emb_add n N).trans (hR.Q_mono (n + N))

/-- The top of `SCone Q` has arbitrarily small neighbourhoods containing a copy of `SCone Q` with
the same top. -/
theorem Regular.homog (hR : K.Regular) : Homog (SCone K.Q) SCone.top := by
  intro V hV
  obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp hV
  choose f hf using fun n ↦ hR.Q_emb_add n N
  let G : (Σ n, K.Q n) → Σ n, K.Q n := Sigma.map (· + N) f
  have hG : IsEmbedding G := (isEmbedding_sigmaMap (add_left_injective N)).mpr hf
  refine ⟨SCone.lift G, SCone.isEmbedding_lift G hG (fun M ↦ ⟨M, fun p hp ↦ ?_⟩)
    (fun M ↦ ⟨M + N, fun p hp ↦ ?_⟩), rfl, fun x ↦ hN ?_⟩
  · exact hp.trans (Nat.le_add_right _ _)
  · exact Nat.le_of_add_le_add_right hp
  · induction x using SCone.rec with
    | htop => exact SCone.top_mem_tail N
    | hmk p => exact SCone.mk_mem_tail.mpr (Nat.le_add_left N p.1)

/-- `SCone Q` does not contain two separated copies of itself. -/
theorem Regular.not_cap_two (hR : K.Regular) : ¬ Cap (SCone K.Q) (SCone K.Q) 2 := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, g ⟨k, SCone.top⟩ ≠ SCone.top := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := hg.injective ((hcon 0).trans (hcon 1).symm)
    exact absurd (Sigma.mk.inj_iff.mp this).1 (by decide)
  have he : IsEmbedding (fun x : SCone K.Q ↦ g ⟨k, x⟩) := hg.comp IsEmbedding.sigmaMk
  have hmem : g ⟨k, SCone.top⟩ ∈ range (SCone.mk : (Σ n, K.Q n) → SCone K.Q) := by
    generalize g ⟨k, SCone.top⟩ = c at hk
    induction c using SCone.rec with
    | htop => exact absurd rfl hk
    | hmk p => exact ⟨p, rfl⟩
  have h1 : SCone K.Q ≼ range (SCone.mk : (Σ n, K.Q n) → SCone K.Q) :=
    heavy_top hR.homog he _ (SCone.isOpenEmbedding_mk.isOpen_range.mem_nhds hmem)
  exact hR.not_emb ((h1.trans (emb_of_range SCone.isOpenEmbedding_mk.isEmbedding)).trans
    (K.sigma_emb_L K.small_Q))

/-- The base family is good. -/
theorem good_base (hR : K.Regular) : K.Good K.Base where
  t1 := by
    rintro (_ | _)
    · exact hR.t1_L
    · have := hR.t1_Q
      exact SCone.t1Space (X := K.Q)
  zd := by
    rintro (_ | _)
    · exact hR.zd_L
    · exact SCone.zd (X := K.Q) hR.zd_Q
  sc := by
    rintro (_ | _)
    · exact hR.sc_L
    · exact SCone.scattered (X := K.Q) hR.sc_Q
  embL := by
    rintro (_ | _)
    · exact Emb.refl K.L
    · exact hR.L_emb
  absorbs := by
    intro b D _ hD
    cases b
    · exact K.L_absorb hD
    · exact K.scone_Q_absorb hD
  hasL := ⟨false, Emb.refl K.L, Emb.refl K.L⟩
  hasQ := ⟨true, Emb.refl (SCone K.Q), Emb.refl (SCone K.Q)⟩
  proper := by
    rintro (_ | _)
    · exact Or.inl (Emb.refl K.L)
    · exact Or.inr ⟨⟨SCone.top, hR.homog⟩, hR.not_cap_two⟩
  sub := by
    rintro (_ | _) S
    · rcases K.sub_L S with hs | hl
      · exact Or.inl hs
      · exact Or.inr ((IsNF.prime (P := K.Base) false).congr hl (emb_subtype S))
    · rcases K.sub_scone_Q S with hs | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl hs
      · exact Or.inr ((IsNF.prime (P := K.Base) false).congr h2 h1)
      · exact Or.inr ((IsNF.prime (P := K.Base) true).congr h2 h1)

end base

section levels

/-- The extended family (`ExtN`). -/
def _root_.Funktor.Open.P58.Fam.extN (F : Fam) : Fam where
  ι := F.ι ⊕ {D : Set (F.ι × Bool) // D.Nonempty}
  P := ExtN F.P

/-- The levels: the base family and its iterated extensions. -/
def lev : ℕ → Fam
  | 0 => ⟨Bool, K.Base⟩
  | n + 1 => (lev n).extN

variable {K}

theorem lev_good (hR : K.Regular) : ∀ n, K.Good (K.lev n).P
  | 0 => good_base hR
  | n + 1 => (lev_good hR n).ext

end levels

section flat

/-- The flat parts of a normal form: the empty space and `L`. -/
def Flat : Bool → Type
  | false => PEmpty
  | true => K.L

instance : ∀ b, TopologicalSpace (K.Flat b)
  | false => inferInstanceAs (TopologicalSpace PEmpty)
  | true => inferInstanceAs (TopologicalSpace K.L)

variable {K} {ι : Type} {P : ι → Type} [∀ i, TopologicalSpace (P i)]

/-- A space in normal form over a good family is mutually embeddable with the sum of a flat part
and a normal form over the proper primes. -/
theorem Good.flat_nf (h : K.Good P) {T : Type} [TopologicalSpace T] (hT : IsNF P T) :
    ∃ (k : Bool) (β : {i // ¬ (P i ≼ K.L)} → Option ℕ),
      (T ≼ K.Flat k ⊕ NF (fun i : {i // ¬ (P i ≼ K.L)} ↦ P i.1) β) ∧
      (K.Flat k ⊕ NF (fun i : {i // ¬ (P i ≼ K.L)} ↦ P i.1) β ≼ T) := by
  obtain ⟨Q, hQ, π, e₁, e₂⟩ := hT
  obtain ⟨e⟩ := nonempty_homeomorph_sigma_split (B := fun q ↦ P (π q)) fun q ↦ P (π q) ≼ K.L
  have hS : IsNF (fun i : {i // ¬ (P i ≼ K.L)} ↦ P i.1)
      (Σ q : {q // ¬ (P (π q) ≼ K.L)}, P (π q)) :=
    ⟨{q // ¬ (P (π q) ≼ K.L)}, inferInstance, fun q ↦ ⟨π q.1, q.2⟩, Emb.refl _, Emb.refl _⟩
  obtain ⟨β, b1, b2⟩ := hS.exists_nf
  have hF : ∃ k : Bool, ((Σ q : {q // P (π q) ≼ K.L}, P (π q)) ≼ K.Flat k) ∧
      (K.Flat k ≼ Σ q : {q // P (π q) ≼ K.L}, P (π q)) := by
    rcases isEmpty_or_nonempty {q // P (π q) ≼ K.L} with hE | ⟨⟨q₀⟩⟩
    · have hE' : IsEmpty (Σ q : {q // P (π q) ≼ K.L}, P (π q)) := ⟨fun x ↦ hE.false x.1⟩
      exact ⟨false, ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩,
        show PEmpty.{1} ≼ _ from ⟨fun x ↦ x.elim, IsEmbedding.of_subsingleton _⟩⟩
    · exact ⟨true, K.sigma_emb_L_of_emb fun q ↦ q.2,
        (h.embL (π q₀)).trans ⟨@Sigma.mk {q // P (π q) ≼ K.L} (fun q ↦ P (π q)) q₀,
          IsEmbedding.sigmaMk⟩⟩
  obtain ⟨k, f1, f2⟩ := hF
  exact ⟨k, β, (e₁.trans (Emb.of_homeomorph e)).trans (Emb.sum f1 b1),
    (Emb.sum f2 b2).trans ((Emb.of_homeomorph e.symm).trans e₂)⟩

/-- **No infinite chain below `C` (good families modulo small spaces).** Let `A p B p C` be sets
of reals as in Problem 58, with `C` scattered with a basis of clopen sets, and assume that every
subspace of `C` containing a copy of `A` is in normal form over a good family. Then there is no
sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of reals with `Aₙ < C` for all `n`. -/
theorem Good.no_chain [Finite ι] (h : K.Good P) {A B C : Set ℝ} (hscC : Scattered C)
    (hzdC : ZD C) (hAB : Precedes A B) (hBC : Precedes B C)
    (hNF : ∀ E : Set C, A ≼ E → IsNF P E) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ n, Lower (As n) (As (n + 1))) ∧ ∀ n, Lower (As n) C := by
  have := Fintype.ofFinite {i // ¬ (P i ≼ K.L)}
  have : ∀ i : {i // ¬ (P i ≼ K.L)}, T1Space (P i.1) := fun i ↦ h.t1 i.1
  have hpr : ∀ i : {i // ¬ (P i ≼ K.L)}, (∃ t : P i.1, Homog (P i.1) t) ∧
      ¬ Cap (P i.1) (P i.1) 2 := fun i ↦ (h.proper i.1).resolve_left i.2
  choose t ht using fun i ↦ (hpr i).1
  have hBC' : B ≼ C := hBC.1.1
  refine no_chain_of_flatNormalForm (fun i : {i // ¬ (P i ≼ K.L)} ↦ P i.1) K.Flat t ht
    (fun i ↦ h.zd i.1) (fun i ↦ (hpr i).2) ?_ (Scattered.of_emb hBC' hscC)
    (ZD.of_emb hBC' hzdC) hscC hzdC hAB hBC fun E hE ↦ h.flat_nf (hNF E hE)
  rintro i (_ | _) hf
  · exact PEmpty.elim (hf.choose (t i))
  · exact i.2 hf

end flat

end SmallPkg

end Funktor.Open.P58
