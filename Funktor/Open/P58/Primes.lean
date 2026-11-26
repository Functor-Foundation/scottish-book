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
import Funktor.Open.P58.Terms

/-!
# Properties of the primes of the extended family (towards Scottish Book Problem 58, part (b))

The theorem `finite_interval` of `NormalForm.lean` needs, for the family of primes: `T₁`, a basis
of clopen sets, a point with `Homog`, and that no prime contains two separated copies of itself.
This file shows that these properties, together with the normal form for subspaces and a bound on
the towers `pt, C(pt), C(C(pt)), …` that embed in a prime, pass from a family `P` to the extended
family `Ext P` of `Exact.lean`.

* `ZD`: a basis of clopen sets; `ZD.sigma`, `SCone.zd`, `ZD.of_emb`.
* `t1Space_sigma`, `SCone.t1Space`.
* `Cone.not_cap_two`: a cone that does not embed in its base does not contain two separated
  copies of itself.
* `Good P N`: the bundle of properties; `good_pt` (the one-point family) and `Good.ext`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section separation

/-- Every point has a basis of clopen neighbourhoods. -/
def ZD (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), U ∈ 𝓝 x → ∃ N : Set X, IsClopen N ∧ x ∈ N ∧ N ⊆ U

theorem ZD.of_emb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≼ Y)
    (hY : ZD Y) : ZD X := by
  obtain ⟨f, hf⟩ := h
  intro x U hU
  rw [hf.toIsInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨N, hN, hxN, hNV⟩ := hY (f x) V hV
  exact ⟨f ⁻¹' N, hN.preimage hf.continuous, hxN, fun y hy ↦ hVU (hNV hy)⟩

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

theorem t1Space_sigma [∀ i, T1Space (X i)] : T1Space (Σ i, X i) := by
  refine ⟨fun ⟨i, x⟩ ↦ ?_⟩
  have h := (isClosedMap_sigmaMk (σ := X) (i := i)) _ (isClosed_singleton (x := x))
  rwa [image_singleton] at h

theorem ZD.sigma (h : ∀ i, ZD (X i)) : ZD (Σ i, X i) := by
  rintro ⟨i, a⟩ U hU
  obtain ⟨N, hN, haN, hNU⟩ := h i a (Sigma.mk i ⁻¹' U) (continuous_sigmaMk.continuousAt hU)
  refine ⟨Sigma.mk i '' N, ⟨isClosedMap_sigmaMk _ hN.1, isOpenMap_sigmaMk _ hN.2⟩,
    ⟨a, haN, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hNU hy

end separation

namespace SCone

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]

/-- The image in the cone of a closed set of the sum of the blocks that meets only finitely many
blocks is closed. -/
theorem isClosed_image_mk {N : Set (Σ n, X n)} (hN : IsClosed N) {J : ℕ}
    (hJ : ∀ p ∈ N, p.1 < J) : IsClosed (mk '' N : Set (SCone X)) := by
  refine ⟨⟨?_, fun _ ↦ ⟨J, fun q hq ↦ ?_⟩⟩⟩
  · have h : mk ⁻¹' ((mk '' N : Set (SCone X))ᶜ) = Nᶜ := by
      rw [preimage_compl, preimage_image_eq N mk_injective]
    rw [h]
    exact hN.isOpen_compl
  · rintro ⟨p, hp, hpq⟩
    have hpq' := mk_injective hpq
    subst hpq'
    exact absurd (hJ p hp) (not_lt.mpr hq)

theorem t1Space [∀ n, T1Space (X n)] : T1Space (SCone X) := by
  have := t1Space_sigma (X := X)
  refine ⟨fun c ↦ ?_⟩
  induction c using SCone.rec with
  | htop =>
    have h : ({top} : Set (SCone X)) = (range mk)ᶜ := by
      ext c
      induction c using SCone.rec with
      | htop => simp [mk_ne_top]
      | hmk p => simp [mk_ne_top]
    rw [h]
    exact isOpenEmbedding_mk.isOpen_range.isClosed_compl
  | hmk p =>
    have h := isClosed_image_mk (X := X) (isClosed_singleton (x := p)) (J := p.1 + 1)
      (fun q (hq : q = p) ↦ hq ▸ Nat.lt_succ_self _)
    rwa [image_singleton] at h

theorem zd (h : ∀ n, ZD (X n)) : ZD (SCone X) := by
  intro c U hU
  induction c using SCone.rec with
  | htop =>
    obtain ⟨N, hN⟩ := mem_nhds_top.mp hU
    exact ⟨tail N, isClopen_tail N, top_mem_tail N, hN⟩
  | hmk p =>
    have hU' : mk ⁻¹' U ∈ 𝓝 p := continuous_mk.continuousAt hU
    obtain ⟨N, hN, hpN, hNU⟩ := ZD.sigma h p _ hU'
    have hN' : IsClopen (N ∩ range (Sigma.mk p.1)) := hN.inter isClopen_range_sigmaMk
    refine ⟨mk '' (N ∩ range (Sigma.mk p.1)),
      ⟨isClosed_image_mk hN'.1 (J := p.1 + 1) ?_, isOpenEmbedding_mk.isOpenMap _ hN'.2⟩,
      ⟨p, ⟨hpN, ⟨p.2, rfl⟩⟩, rfl⟩, ?_⟩
    · rintro q ⟨-, y, rfl⟩
      exact Nat.lt_succ_self _
    · rintro _ ⟨q, hq, rfl⟩
      exact hNU hq.1

end SCone

/-- A cone that does not embed in its base does not contain two separated copies of itself. -/
theorem Cone.not_cap_two {Z : Type u} [TopologicalSpace Z] (h : ¬ (Cone Z ≼ Z)) :
    ¬ Cap (Cone Z) (Cone Z) 2 := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, g ⟨k, SCone.top⟩ ≠ SCone.top := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := hg.injective ((hcon 0).trans (hcon 1).symm)
    exact absurd (Sigma.mk.inj_iff.mp this).1 (by decide)
  have he : IsEmbedding (fun x : Cone Z ↦ g ⟨k, x⟩) := hg.comp IsEmbedding.sigmaMk
  have hr : ∀ c : Cone Z, c ≠ SCone.top → c ∈ range (SCone.mk : (Σ _ : ℕ, Z) → Cone Z) := by
    intro c
    induction c using SCone.rec with
    | htop => exact fun hc ↦ absurd rfl hc
    | hmk p => exact fun _ ↦ ⟨p, rfl⟩
  obtain ⟨n, hn⟩ := Cone.emb_sigma ((Cone.emb_of_mem_open he
    SCone.isOpenEmbedding_mk.isOpen_range (hr _ hk)).trans
    (emb_of_range SCone.isOpenEmbedding_mk.isEmbedding))
  exact h hn

section good

variable {ι : Type}

/-- The towers `pt, C(pt), C(C(pt)), …`. -/
def tw : ℕ → Tm
  | 0 => .pt
  | n + 1 => .cone (tw n)

theorem tw_emb_succ (n : ℕ) : (tw n).space ≼ (tw (n + 1)).space :=
  show (tw n).space ≼ Cone (tw n).space from
    emb_sigma_nat_self.trans (emb_sigma_scone (X := fun _ ↦ (tw n).space))

/-- The properties of a family of primes used in the proof that there are finitely many classes
between two covering steps: `T₁`, bases of clopen sets, points with `Homog`, no two separated
copies of a prime in itself, the tower of height `N + 1` embeds in no prime, and every subspace of
a prime is in normal form. -/
structure Good (P : ι → Type) [∀ i, TopologicalSpace (P i)] (N : ℕ) : Prop where
  t1 : ∀ i, T1Space (P i)
  zd : ∀ i, ZD (P i)
  homog : ∀ i, ∃ t : P i, Homog (P i) t
  one : ∀ i, ¬ Cap (P i) (P i) 2
  tower : ∀ i, ¬ ((tw (N + 1)).space ≼ P i)
  sub : ∀ i (S : Set (P i)), IsNF P S

variable {P : ι → Type} [∀ i, TopologicalSpace (P i)] {N : ℕ}

theorem Good.t1_mem (h : Good P N) : ∀ m, T1Space (Mem P m)
  | (i, false) => h.t1 i
  | (i, true) => by
    have := h.t1 i
    exact t1Space_sigma (X := fun _ : ℕ ↦ P i)

theorem Good.zd_mem (h : Good P N) : ∀ m, ZD (Mem P m)
  | (i, false) => h.zd i
  | (i, true) => ZD.sigma fun _ ↦ h.zd i

/-- The tower of height `N + 1` does not embed in a sum of members. -/
theorem Good.not_tw_emb_sum (h : Good P N) (D : Set (ι × Bool)) :
    ¬ ((tw (N + 1)).space ≼ Σ m : D, Mem P m.1) := by
  intro hc
  obtain ⟨⟨⟨i, b⟩, hm⟩, hi⟩ := Cone.emb_sigma (Z := (tw N).space) hc
  cases b with
  | false => exact h.tower i hi
  | true =>
    obtain ⟨_, hi'⟩ := Cone.emb_sigma (Z := (tw N).space) (Y := fun _ : ℕ ↦ P i) hi
    exact h.tower i hi'

/-- The cone over a sum of members does not embed in that sum. -/
theorem Good.not_cone_emb_sum (h : Good P N) (D : Set (ι × Bool)) :
    ¬ (Cone (Σ m : D, Mem P m.1) ≼ Σ m : D, Mem P m.1) := by
  intro hc
  have x := hc.choose SCone.top
  have hall : ∀ n, (tw n).space ≼ Σ m : D, Mem P m.1 := by
    intro n
    induction n with
    | zero => exact show Pt ≼ _ from ⟨fun _ ↦ x, IsEmbedding.of_subsingleton _⟩
    | succ n ih =>
      exact show Cone (tw n).space ≼ _ from (SCone.emb_of_blocks (X := fun _ ↦ (tw n).space)
        (Y := fun _ ↦ Σ m : D, Mem P m.1) fun _ ↦ ih).trans hc
  exact h.not_tw_emb_sum D (hall (N + 1))

/-- The one-point family. -/
theorem good_pt : Good (fun _ : Unit ↦ Pt) 0 where
  t1 := fun _ ↦ inferInstanceAs (T1Space Pt)
  zd := fun _ x U hU ↦ ⟨univ, isClopen_univ, mem_univ _, fun y _ ↦ by
    rw [Subsingleton.elim y x]
    exact mem_of_mem_nhds hU⟩
  homog := fun _ ↦ ⟨PUnit.unit, fun V hV ↦ ⟨id, IsEmbedding.id, rfl, fun x ↦ by
    rw [Subsingleton.elim x PUnit.unit]
    exact mem_of_mem_nhds hV⟩⟩
  one := fun _ ⟨g, hg⟩ ↦ by
    have := hg.injective (Subsingleton.elim (g ⟨0, PUnit.unit⟩) (g ⟨1, PUnit.unit⟩))
    exact absurd (Sigma.mk.inj_iff.mp this).1 (by decide)
  tower := fun _ ↦ show ¬ (Cone Pt ≼ Pt) from Cone.not_emb_finite
  sub := fun i S ↦ by
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hS
      exact (IsNF.prime (P := fun _ : Unit ↦ Pt) i).congr
        ⟨fun _ ↦ ⟨x, hx⟩, IsEmbedding.of_subsingleton _⟩
        ⟨fun _ ↦ PUnit.unit, IsEmbedding.of_subsingleton _⟩
    · have : IsEmpty S := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hS)
      exact IsNF.of_isEmpty

/-- **The properties pass to the extended family.** -/
theorem Good.ext [Finite ι] (h : Good P N) : Good (Ext P) (N + 1) where
  t1 := by
    rintro (i | D)
    · exact h.t1 i
    · have := fun m : D ↦ h.t1_mem m.1
      have := t1Space_sigma (X := fun m : D ↦ Mem P m.1)
      exact SCone.t1Space (X := fun _ ↦ Σ m : D, Mem P m.1)
  zd := by
    rintro (i | D)
    · exact h.zd i
    · exact SCone.zd (X := fun _ ↦ Σ m : D, Mem P m.1) fun _ ↦ ZD.sigma fun m ↦ h.zd_mem m.1
  homog := by
    rintro (i | D)
    · exact h.homog i
    · exact ⟨SCone.top, Cone.homog _⟩
  one := by
    rintro (i | D)
    · exact h.one i
    · exact Cone.not_cap_two (h.not_cone_emb_sum D)
  tower := by
    rintro (i | D) hc
    · exact h.tower i ((tw_emb_succ (N + 1)).trans hc)
    · rcases (Cone.emb_cone_iff (A := (tw (N + 1)).space)
        (B := Σ m : D, Mem P m.1)).mp hc with h' | h'
      · exact h.not_tw_emb_sum D ((tw_emb_succ (N + 1)).trans h')
      · exact h.not_tw_emb_sum D ((Cone.finEmb_iff (A := (tw N).space)).mp h')
  sub := Ext.isNF_subset h.sub

end good

end Funktor.Open.P58
