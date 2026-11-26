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
import Funktor.Open.P58.Labelled
import Funktor.Open.P58.Generic

/-!
# The structure theorem with multiplicities (towards Scottish Book Problem 58, part (b))

Let `P i` (`i : ι`, `ι` finite) be a family of spaces ("primes"). Its *members* are the primes and
the countable sums of copies of a prime (`Mem P`). The *extended family* `Ext P` consists of the
primes and of the cones over the sums of sets of members.

* `IsNF.finEmb_members`: a space in normal form embeds in finitely many copies of the sum of the
  members that embed in it.
* `SCone.nf_tail`: a cone over blocks in normal form is, after removing finitely many blocks,
  mutually embeddable with the cone over a sum of members.
* `Ext.isNF_subset`: if every subspace of every prime is in normal form over `P`, then every
  subspace of every space of the extended family is in normal form over `Ext P`.

This is the version with multiplicities of `Plus.gen_subset` (`Struct.lean`).
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section finemb

/-- A finite disjoint sum of spaces embeddable in finitely many copies of `Z` is embeddable in
finitely many copies of `Z`. -/
theorem FinEmb.sigma_finite {κ : Type} [Finite κ] {B : κ → Type u} [∀ k, TopologicalSpace (B k)]
    {Z : Type u} [TopologicalSpace Z] (h : ∀ k, FinEmb (B k) Z) : FinEmb (Σ k, B k) Z := by
  choose n hn using h
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ k, Fin (n k))
  exact ⟨K, ((Emb.sigma' hn).trans (sigma_sigma_emb (X := fun (k : κ) (_ : Fin (n k)) ↦ Z))).trans
    ⟨Sigma.map e fun _ z ↦ z, (isEmbedding_sigmaMap (σ := fun _ : (Σ k, Fin (n k)) ↦ Z)
      (τ := fun _ : Fin K ↦ Z) e.injective).mpr fun _ ↦ IsEmbedding.id⟩⟩

/-- A column of a normal form embeds in countably many copies. -/
theorem col_nat {Z : Type u} [TopologicalSpace Z] (o : Option ℕ) :
    (Σ _ : {s : ℕ // ∀ n, o = some n → s < n}, Z) ≼ Σ _ : ℕ, Z :=
  ⟨Sigma.map Subtype.val fun _ z ↦ z, (isEmbedding_sigmaMap
    (σ := fun _ : {s : ℕ // ∀ n, o = some n → s < n} ↦ Z) (τ := fun _ : ℕ ↦ Z)
    Subtype.val_injective).mpr fun _ ↦ IsEmbedding.id⟩

/-- A column of finite multiplicity `k` embeds in `k` copies. -/
theorem col_fin {Z : Type u} [TopologicalSpace Z] {o : Option ℕ} {k : ℕ} (ho : o = some k) :
    (Σ _ : {s : ℕ // ∀ n, o = some n → s < n}, Z) ≼ Σ _ : Fin k, Z :=
  ⟨Sigma.map (fun s ↦ (⟨s.1, s.2 k ho⟩ : Fin k)) fun _ z ↦ z, (isEmbedding_sigmaMap
    (f₁ := fun s : {s : ℕ // ∀ n, o = some n → s < n} ↦ (⟨s.1, s.2 k ho⟩ : Fin k))
    (σ := fun _ ↦ Z) (τ := fun _ : Fin k ↦ Z) fun a b hab ↦ by
      have h' := congrArg Fin.val hab
      exact Subtype.ext h').mpr fun _ ↦ IsEmbedding.id⟩

end finemb

section exact

variable {ι : Type} (P : ι → Type u) [∀ i, TopologicalSpace (P i)]

/-- The members of the family: the primes and the countable sums of copies of a prime. -/
def Mem : ι × Bool → Type u
  | (i, false) => P i
  | (i, true) => Σ _ : ℕ, P i

instance : ∀ m, TopologicalSpace (Mem P m)
  | (i, false) => inferInstanceAs (TopologicalSpace (P i))
  | (i, true) => inferInstanceAs (TopologicalSpace (Σ _ : ℕ, P i))

/-- The extended family: the primes and the cones over the sums of sets of members. -/
def Ext : ι ⊕ Set (ι × Bool) → Type u
  | .inl i => P i
  | .inr D => Cone (Σ m : D, Mem P m.1)

instance : ∀ s, TopologicalSpace (Ext P s)
  | .inl i => inferInstanceAs (TopologicalSpace (P i))
  | .inr D => inferInstanceAs (TopologicalSpace (Cone (Σ m : D, Mem P m.1)))

variable {P}

theorem mem_emb_sigma (D : Set (ι × Bool)) (m : D) : Mem P m.1 ≼ Σ m : D, Mem P m.1 :=
  ⟨@Sigma.mk D (fun m ↦ Mem P m.1) m, IsEmbedding.sigmaMk⟩

/-- If every subspace of each summand is in normal form, so is every subspace of a countable
disjoint sum. -/
theorem IsNF.of_subset_sigma {κ : Type} [Countable κ] {B : κ → Type u}
    [∀ k, TopologicalSpace (B k)] (h : ∀ k (S : Set (B k)), IsNF P S) (S : Set (Σ k, B k)) :
    IsNF P S := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigma_traces S
  exact (IsNF.sigma fun k ↦ h k _).congr (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)

/-- Subspaces of members are in normal form. -/
theorem isNF_subset_mem (hU : ∀ i (S : Set (P i)), IsNF P S) :
    ∀ m (S : Set (Mem P m)), IsNF P S
  | (i, false), S => hU i S
  | (i, true), S => IsNF.of_subset_sigma (B := fun _ : ℕ ↦ P i) (fun _ S ↦ hU i S) S

/-- A space in normal form embeds in finitely many copies of the sum of the members that embed
in it. -/
theorem IsNF.finEmb_members [Finite ι] {T : Type u} [TopologicalSpace T] (h : IsNF P T)
    (D : Set (ι × Bool)) (hD : ∀ m, Mem P m ≼ T → m ∈ D) : FinEmb T (Σ m : D, Mem P m.1) := by
  obtain ⟨β, e₁, e₂⟩ := h.exists_nf
  have hcol : NF P β ≼ Σ i : ι, Σ _ : {s : ℕ // ∀ n, β i = some n → s < n}, P i := by
    have h1 : NF P β ≼ Σ r : (Σ i : ι, {s : ℕ // ∀ n, β i = some n → s < n}), P r.1 :=
      ⟨Sigma.map (fun p : {p : ι × ℕ // okSlot β p} ↦
          (⟨p.1.1, ⟨p.1.2, p.2⟩⟩ : Σ i : ι, {s : ℕ // ∀ n, β i = some n → s < n}))
          fun _ y ↦ y,
        (isEmbedding_sigmaMap (f₁ := fun p : {p : ι × ℕ // okSlot β p} ↦
          (⟨p.1.1, ⟨p.1.2, p.2⟩⟩ : Σ i : ι, {s : ℕ // ∀ n, β i = some n → s < n}))
          (σ := fun p ↦ P p.1.1) (τ := fun r ↦ P r.1) (by
            rintro ⟨⟨i, s⟩, hs⟩ ⟨⟨i', s'⟩, hs'⟩ hpq
            obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp hpq
            have h' := congrArg Subtype.val (eq_of_heq hh)
            exact Subtype.ext (Prod.ext rfl h'))).mpr fun _ ↦ IsEmbedding.id⟩
    exact h1.trans (sigma_sigma_emb'
      (X := fun (i : ι) (_ : {s : ℕ // ∀ n, β i = some n → s < n}) ↦ P i))
  have hcols : ∀ i : ι, FinEmb (Σ _ : {s : ℕ // ∀ n, β i = some n → s < n}, P i)
      (Σ m : D, Mem P m.1) := by
    intro i
    obtain hβ | ⟨k, hβ⟩ : β i = none ∨ ∃ k, β i = some k := by cases β i <;> simp
    · have hω : (Σ _ : ℕ, P i) ≼ NF P β :=
        ⟨Sigma.map (fun n : ℕ ↦ (⟨(i, n), fun m hm ↦ absurd (hβ.symm.trans hm) (by simp)⟩ :
            {p : ι × ℕ // okSlot β p})) fun _ y ↦ y,
          (isEmbedding_sigmaMap (f₁ := fun n : ℕ ↦
            (⟨(i, n), fun m hm ↦ absurd (hβ.symm.trans hm) (by simp)⟩ :
              {p : ι × ℕ // okSlot β p}))
            (σ := fun _ ↦ P i) (τ := fun p ↦ P p.1.1) fun a b hab ↦ by
              have h' := congrArg (fun p : {p : ι × ℕ // okSlot β p} ↦ p.1.2) hab
              exact h').mpr fun _ ↦ IsEmbedding.id⟩
      have hmem : ((i, true) : ι × Bool) ∈ D := hD _ (hω.trans e₂)
      exact FinEmb.of_emb ((col_nat _).trans (mem_emb_sigma D ⟨(i, true), hmem⟩))
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, (col_fin hβ).trans ⟨fun x ↦ x.1.elim0, IsEmbedding.of_subsingleton _⟩⟩
      · have hP : P i ≼ NF P β := emb_fin_one.trans (cap_column P fun m hm ↦ by
          rw [hβ] at hm
          exact Option.some.inj hm ▸ hk)
        have hmem : ((i, false) : ι × Bool) ∈ D := hD _ (hP.trans e₂)
        exact ⟨k, (col_fin hβ).trans (Emb.sigma' fun _ ↦ mem_emb_sigma D ⟨(i, false), hmem⟩)⟩
  exact FinEmb.emb_trans (e₁.trans hcol) (FinEmb.sigma_finite hcols)

/-- A cone over blocks in normal form is, after removing finitely many blocks, mutually
embeddable with the cone over the sum of the members that embed in infinitely many blocks. -/
theorem SCone.nf_tail [Finite ι] {B : ℕ → Type u} [∀ n, TopologicalSpace (B n)]
    (h : ∀ n, IsNF P (B n)) :
    ∃ (D : Set (ι × Bool)) (J : ℕ), (Cone (Σ m : D, Mem P m.1) ≼ SCone fun n ↦ B (n + J)) ∧
      (SCone (fun n ↦ B (n + J)) ≼ Cone (Σ m : D, Mem P m.1)) := by
  let D : Set (ι × Bool) := {m | ∃ᶠ n in atTop, Mem P m ≼ B n}
  have hev : ∀ᶠ n in atTop, ∀ m, Mem P m ≼ B n → m ∈ D := by
    rw [eventually_all]
    intro m
    by_cases hm : m ∈ D
    · exact Eventually.of_forall fun _ _ ↦ hm
    · filter_upwards [not_frequently.mp hm] with n hn h using absurd h hn
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  refine ⟨D, J, SCone.cone_sigma_emb_of_frequently (X := fun n ↦ B (n + J))
    (Z := fun m : D ↦ Mem P m.1) fun m ↦ ?_, ?_⟩
  · rw [frequently_atTop]
    intro a
    obtain ⟨b, hb, hmb⟩ := frequently_atTop.mp m.2 (a + J)
    refine ⟨b - J, by omega, ?_⟩
    have hbJ : b - J + J = b := by omega
    show Mem P m.1 ≼ B (b - J + J)
    rw [hbJ]
    exact hmb
  · have hk : ∀ n, FinEmb (B (n + J)) (Σ m : D, Mem P m.1) := fun n ↦
      (h (n + J)).finEmb_members D (hJ (n + J) (Nat.le_add_left J n))
    choose k hk using hk
    exact SCone.emb_cone_of_blocks (X := fun n ↦ B (n + J)) k hk

/-- Subspaces of a cone over a sum of members are in normal form over the extended family. -/
theorem Ext.isNF_subset_cone [Finite ι] (hU : ∀ i (S : Set (P i)), IsNF P S)
    (D₀ : Set (ι × Bool)) (E : Set (Cone (Σ m : D₀, Mem P m.1))) : IsNF (Ext P) E := by
  have hblock : ∀ n, IsNF P (SCone.blockOf E n) := fun n ↦
    IsNF.of_subset_sigma (B := fun m : D₀ ↦ Mem P m.1) (fun m S ↦ isNF_subset_mem hU m.1 S) _
  have hup : ∀ {T : Type u} [TopologicalSpace T], IsNF P T → IsNF (Ext P) T := fun h ↦
    h.map Sum.inl fun i ↦ ⟨Emb.refl (P i), Emb.refl (P i)⟩
  by_cases htop : SCone.top ∈ E
  · obtain ⟨e⟩ := SCone.nonempty_homeomorph_of_top_mem E htop
    obtain ⟨D, J, h1, h2⟩ := SCone.nf_tail hblock
    have hsum : IsNF (Ext P) ((Σ n : Fin J, SCone.blockOf E n) ⊕
        SCone fun n ↦ SCone.blockOf E (n + J)) :=
      IsNF.sum (IsNF.sigma fun n : Fin J ↦ hup (hblock n))
        ((IsNF.prime (P := Ext P) (.inr D)).congr h1 h2)
    exact (hsum.congr (SCone.sum_emb (X := fun n ↦ SCone.blockOf E n) J)
      (SCone.emb_split (X := fun n ↦ SCone.blockOf E n) J)).congr
      (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)
  · obtain ⟨e⟩ := SCone.nonempty_homeomorph_sigma_of_top_notMem E htop
    exact (hup (IsNF.sigma hblock)).congr (Emb.of_homeomorph e.symm) (Emb.of_homeomorph e)

/-- **Structure theorem with multiplicities.** If every subspace of every prime is in normal form
over the family `P`, then every subspace of every space of the extended family is in normal form
over the extended family. -/
theorem Ext.isNF_subset [Finite ι] (hU : ∀ i (S : Set (P i)), IsNF P S) :
    ∀ s (S : Set (Ext P s)), IsNF (Ext P) S
  | .inl i, S => (hU i S).map Sum.inl fun i ↦ ⟨Emb.refl (P i), Emb.refl (P i)⟩
  | .inr D, S => Ext.isNF_subset_cone hU D S

end exact

end Funktor.Open.P58
