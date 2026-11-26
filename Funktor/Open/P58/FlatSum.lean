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
import Funktor.Open.P58.NormalForm

/-!
# Finitely many classes between two covering steps: normal forms with a flat summand

A variant of `interval_bound` and `no_chain_of_normalForm` (file `NormalForm.lean`) for Scottish
Book Problem 58, part (b), prepared for countable sets of infinite Cantor-Bendixson rank.

Differences from `NormalForm.lean`:

* the normal form is `F k ⊕ NF S β`, where `F k` is one of finitely many *flat parts*: spaces
  that contain no copy of any `S i` (in the application: the empty space and a fixed space of
  limit rank);
* the normal form is assumed only for the subspaces of `C` that contain a copy of `A`.

The proof uses `exists_reduced`, `cap_bound`, `cap_sum` and `cap_column` unchanged.

* `interval_bound_flat`: bounded multiplicities.
* `finite_interval_flat`: finitely many normal forms.
* `no_chain_of_flatNormalForm`: for sets of reals `A p B p C` there is no sequence
  `A = A₀ < A₁ < A₂ < ⋯` with all `Aₙ < C`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

section flat

variable {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)]
variable {κ : Type*} (F : κ → Type*) [∀ k, TopologicalSpace (F k)]
variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- A space that contains no copy of `T` does not add to the number of separated copies of
`T`. -/
theorem not_cap_sum_of_not_emb {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [TopologicalSpace Y] {t : T} (ht : Homog T t) (hX : ¬ (T ≼ X)) {k : ℕ}
    (hY : ¬ Cap T Y k) : ¬ Cap T (X ⊕ Y) k := by
  intro hc
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hY (h0 ▸ cap_zero T Y)
  have hc' : Cap T (X ⊕ Y) (0 + m + 1) := by
    rw [Nat.zero_add]
    exact hc
  rcases cap_sum ht hc' with h | h
  · exact hX (Emb.trans ⟨@Sigma.mk (Fin (0 + 1)) (fun _ ↦ T) 0, IsEmbedding.sigmaMk⟩ h)
  · exact hY h

/-- **Bounded multiplicities between two covering steps, with flat parts.** Let `S i` be
finitely many spaces as in `interval_bound`, let `F k` be spaces containing no copy of any `S i`,
let `A ≼ B ≼ C` be two covering steps, and assume that every subspace of `C` containing a copy of
`A` is equivalent to some `F k ⊕ NF S β`. Then there is a bound `M` such that every such subspace
is equivalent to some `F k ⊕ NF S β` all of whose finite multiplicities are at most `M`. -/
theorem interval_bound_flat [Fintype ι] [∀ i, T1Space (S i)] [T1Space B] [T1Space C]
    (t : ∀ i, S i) (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (hF : ∀ i k, ¬ (S i ≼ F k)) (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : A ≼ B) (hBC : B ≼ C) (hcovAB : ∀ E : Set B, A ≼ E → (E ≼ A) ∨ (B ≼ E))
    (hcovBC : ∀ E : Set C, B ≼ E → (E ≼ B) ∨ (C ≼ E))
    (hNF : ∀ E : Set C, A ≼ E →
      ∃ (k : κ) (β : ι → Option ℕ), (E ≼ F k ⊕ NF S β) ∧ (F k ⊕ NF S β ≼ E)) :
    ∃ M : ℕ, ∀ E : Set C, A ≼ E → ∃ (k : κ) (β : ι → Option ℕ),
      (∀ i n, β i = some n → n ≤ M) ∧ (E ≼ F k ⊕ NF S β) ∧ (F k ⊕ NF S β ≼ E) := by
  classical
  let kk : ι → ℕ := fun i ↦ if h : ∃ k, ¬ Cap (S i) A k then Nat.find h else 0
  refine ⟨∑ i, (kk i + 2), fun E hAE ↦ ?_⟩
  obtain ⟨k, β, hE1, hE2⟩ := hNF E hAE
  obtain ⟨β', h1, h2, h3⟩ := exists_reduced S t ht hzd hone β Finset.univ
  refine ⟨k, β', fun i n hn ↦ ?_, hE1.trans (Emb.sum (Emb.refl _) h1),
    (Emb.sum (Emb.refl _) h2).trans hE2⟩
  rcases n with _ | n
  · exact Nat.zero_le _
  obtain ⟨k₀, hk₀⟩ := h3 i (Finset.mem_univ i) n hn
  have hk₁ : ¬ Cap (S i) (F k ⊕ NF S β) k₀ := not_cap_sum_of_not_emb (ht i) (hF i k) hk₀
  have hA : ∃ k, ¬ Cap (S i) A k := ⟨k₀, fun hc ↦ hk₁ (hc.mono (hAE.trans hE1))⟩
  have hC : ¬ Cap (S i) C (kk i + 2) := by
    have hkk : kk i = Nat.find hA := dif_pos hA
    rw [hkk]
    exact cap_bound (ht i) hscB hzdB hscC hzdC hAB hBC hcovAB hcovBC (Nat.find_spec hA)
  have hinr : NF S β ≼ F k ⊕ NF S β := ⟨Sum.inr, IsEmbedding.inr⟩
  have hcol : Cap (S i) C (n + 1) :=
    ((cap_column S fun m hm ↦ by rw [hn] at hm; exact (Option.some.inj hm).le).mono
      ((h2.trans hinr).trans hE2)).mono (emb_subtype E)
  have hlt : n + 1 < kk i + 2 := by
    by_contra hcon
    exact hC (hcol.of_le (by omega))
  exact hlt.le.trans (Finset.single_le_sum (f := fun i ↦ kk i + 2) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i))

/-- **Finitely many classes between two covering steps, with flat parts.** Under the hypotheses
of `interval_bound_flat`, with finitely many flat parts, finitely many normal forms represent, up
to mutual embeddability, all subspaces of `C` that contain a copy of `A`. -/
theorem finite_interval_flat [Fintype ι] [Finite κ] [∀ i, T1Space (S i)] [T1Space B]
    [T1Space C] (t : ∀ i, S i) (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (hF : ∀ i k, ¬ (S i ≼ F k)) (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : A ≼ B) (hBC : B ≼ C) (hcovAB : ∀ E : Set B, A ≼ E → (E ≼ A) ∨ (B ≼ E))
    (hcovBC : ∀ E : Set C, B ≼ E → (E ≼ B) ∨ (C ≼ E))
    (hNF : ∀ E : Set C, A ≼ E →
      ∃ (k : κ) (β : ι → Option ℕ), (E ≼ F k ⊕ NF S β) ∧ (F k ⊕ NF S β ≼ E)) :
    ∃ G : Set (κ × (ι → Option ℕ)), G.Finite ∧ ∀ E : Set C, A ≼ E →
      ∃ p ∈ G, (E ≼ F p.1 ⊕ NF S p.2) ∧ (F p.1 ⊕ NF S p.2 ≼ E) := by
  obtain ⟨M, hM⟩ := interval_bound_flat S F t ht hzd hone hF hscB hzdB hscC hzdC hAB hBC
    hcovAB hcovBC hNF
  have h0 : {o : Option ℕ | ∀ n, o = some n → n ≤ M}.Finite :=
    (((Set.finite_Iic M).image some).insert none).subset (by
      rintro (_ | n) h
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨n, h n rfl, rfl⟩)
  have hfin : {β : ι → Option ℕ | ∀ i n, β i = some n → n ≤ M}.Finite :=
    (Set.Finite.pi' fun _ : ι ↦ h0).subset fun β hβ i ↦ hβ i
  refine ⟨(univ : Set κ) ×ˢ {β : ι → Option ℕ | ∀ i n, β i = some n → n ≤ M},
    Set.finite_univ.prod hfin, fun E hE ↦ ?_⟩
  obtain ⟨k, β, hb, h⟩ := hM E hE
  exact ⟨(k, β), ⟨mem_univ _, hb⟩, h⟩

end flat

section reals

open ScottishBook58

variable {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)]
variable {κ : Type*} (F : κ → Type*) [∀ k, TopologicalSpace (F k)]

/-- **Two mutually embeddable members in every sequence between `A` and `C` (normal forms with
flat parts).** Let `A p B p C` be sets of reals as in Problem 58, with `B` and `C` scattered with
bases of clopen sets, and assume the hypotheses of `finite_interval_flat`. Then every sequence of
sets of reals between `A` and `C` contains two mutually embeddable members. -/
theorem exists_equiv_pair_of_flatNormalForm [Fintype ι] [Finite κ] [∀ i, T1Space (S i)]
    (t : ∀ i, S i) (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (hF : ∀ i k, ¬ (S i ≼ F k)) {A B C : Set ℝ}
    (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : Precedes A B) (hBC : Precedes B C)
    (hNF : ∀ E : Set C, A ≼ E →
      ∃ (k : κ) (β : ι → Option ℕ), (E ≼ F k ⊕ NF S β) ∧ (F k ⊕ NF S β ≼ E))
    (Es : ℕ → Set ℝ) (hE : ∀ k, (A ≼ Es k) ∧ (Es k ≼ C)) :
    ∃ i j, i < j ∧ (Es i ≼ Es j) ∧ (Es j ≼ Es i) := by
  obtain ⟨G, hG, hGE⟩ := finite_interval_flat S F t ht hzd hone hF hscB hzdB hscC hzdC
    hAB.1.1 hBC.1.1 (cover_of_precedes hAB) (cover_of_precedes hBC) hNF
  have hp : ∀ n, ∃ p ∈ G, (Es n ≼ F p.1 ⊕ NF S p.2) ∧ (F p.1 ⊕ NF S p.2 ≼ Es n) := by
    intro n
    obtain ⟨f, hf⟩ := (hE n).2
    have e1 : Es n ≼ range f := Emb.of_homeomorph hf.toHomeomorph
    have e2 : range f ≼ Es n := emb_of_range hf
    obtain ⟨p, hpG, h1, h2⟩ := hGE (range f) ((hE n).1.trans e1)
    exact ⟨p, hpG, e1.trans h1, h2.trans e2⟩
  choose p hpG h1 h2 using hp
  have := hG.to_subtype
  obtain ⟨n, m, hne, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (⟨p n, hpG n⟩ : G)
  have h' : p n = p m := congrArg Subtype.val h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨n, m, hlt, (h1 n).trans (h' ▸ h2 m), (h1 m).trans (h'.symm ▸ h2 n)⟩
  · exact ⟨m, n, hlt, (h1 m).trans (h'.symm ▸ h2 n), (h1 n).trans (h' ▸ h2 m)⟩

/-- **No infinite chain below `C` (normal forms with flat parts).** Under the hypotheses of
`exists_equiv_pair_of_flatNormalForm` there is no sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of
reals with `Aₙ < C` for all `n`. -/
theorem no_chain_of_flatNormalForm [Fintype ι] [Finite κ] [∀ i, T1Space (S i)]
    (t : ∀ i, S i) (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (hF : ∀ i k, ¬ (S i ≼ F k)) {A B C : Set ℝ}
    (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : Precedes A B) (hBC : Precedes B C)
    (hNF : ∀ E : Set C, A ≼ E →
      ∃ (k : κ) (β : ι → Option ℕ), (E ≼ F k ⊕ NF S β) ∧ (F k ⊕ NF S β ≼ E)) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ n, Lower (As n) (As (n + 1))) ∧ ∀ n, Lower (As n) C :=
  no_chain_of_pairs
    (exists_equiv_pair_of_flatNormalForm S F t ht hzd hone hF hscB hzdB hscC hzdC hAB hBC hNF)

end reals

end Funktor.Open.P58
