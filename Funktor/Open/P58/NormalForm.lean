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
import Funktor.Open.P58.CapSum

/-!
# Finitely many classes between two covering steps, given a normal form

This file is a *conditional* formalization of a statement about Scottish Book Problem 58,
part (b). The condition is a normal form for the subspaces of the top space `C`, taken as a
hypothesis (`hNF` below). For countable metric spaces of finite rank such a normal form is a
theorem of W. D. Gillam (Topology Appl. 153 (2006), 1132-1140); that theorem is **not**
formalized here.

Setting: a finite family of spaces `S i` with points `t i` such that `Homog (S i) (t i)`, each
`S i` a `T₁` space with a basis of clopen sets and not containing two separated copies of
itself. For a multiplicity function `β : ι → Option ℕ` (`none` stands for `ω`), `NF S β` is the
disjoint sum of `β i` copies of `S i`.

* `absorb_of_cap`: a normal form containing arbitrarily many separated copies of `S i` absorbs
  one more copy of `S i`.
* `drop_column`: a finite column of copies of `S i` can be removed from such a normal form.
* `cap_bound`: across two covering steps the number of separated copies grows by at most two.
* `interval_bound`, `finite_interval`: if `A ≼ B ≼ C` are two covering steps and every subspace
  of `C` is equivalent to a normal form, then the subspaces of `C` containing a copy of `A` fall
  into finitely many classes of mutual embeddability.
* `no_chain_of_normalForm`: for sets of reals `A p B p C` (the relation of Problem 58) under the
  same hypotheses there is no sequence `A = A₀ < A₁ < A₂ < ⋯` with all `Aₙ < C`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

section absorb

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

theorem emb_sum_right_comm (A B C : Type*) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : (A ⊕ B) ⊕ C ≼ (A ⊕ C) ⊕ B :=
  Emb.of_homeomorph (((Homeomorph.sumAssoc A B C).trans
    ((Homeomorph.refl A).sumCongr (Homeomorph.sumComm B C))).trans
    (Homeomorph.sumAssoc A C B).symm)

/-- If a summand of a disjoint sum absorbs `T`, so does the sum. -/
theorem absorb_sigma {σ : Type*} {Z : σ → Type*} [∀ s, TopologicalSpace (Z s)] (s₀ : σ)
    (h : Z s₀ ⊕ T ≼ Z s₀) : (Σ s, Z s) ⊕ T ≼ Σ s, Z s := by
  have hO : IsClopen (range (Sigma.mk s₀ : Z s₀ → Σ s, Z s)) := isClopen_range_sigmaMk
  have h1 : (range (Sigma.mk s₀ : Z s₀ → Σ s, Z s)) ≼ Z s₀ := emb_of_range IsEmbedding.sigmaMk
  have h2 : Z s₀ ≼ (range (Sigma.mk s₀ : Z s₀ → Σ s, Z s)) :=
    emb_set_of_forall_mem IsEmbedding.sigmaMk _ fun x ↦ mem_range_self x
  exact ((((Emb.sum ((emb_sum_of_isClopen hO).trans (Emb.sum h1 (Emb.refl _)))
    (Emb.refl T)).trans (emb_sum_right_comm _ _ _)).trans (Emb.sum h (Emb.refl _))).trans
    (Emb.sum h2 (Emb.refl _))).trans (sum_emb_of_isClopen hO)

/-- A space that embeds in the complement of a clopen set containing a copy of `T` absorbs
`T`. -/
theorem absorb_of_compl {O : Set X} (hO : IsClopen O) (h₁ : X ≼ (Oᶜ : Set X)) (h₂ : T ≼ O) :
    X ⊕ T ≼ X :=
  ((Emb.sum h₁ h₂).trans (Emb.of_homeomorph (Homeomorph.sumComm _ _))).trans
    (sum_emb_of_isClopen hO)

/-- The complement of a summand of a disjoint sum embeds in the sum of the other summands. -/
theorem compl_slot_emb {σ : Type*} {Z : σ → Type*} [∀ s, TopologicalSpace (Z s)] (s₀ : σ) :
    ((range (Sigma.mk s₀ : Z s₀ → Σ s, Z s))ᶜ : Set (Σ s, Z s)) ≼
      Σ q : {s // s ≠ s₀}, Z q.1 := by
  have he : IsEmbedding (Sigma.map Subtype.val (fun _ x ↦ x) :
      (Σ q : {s // s ≠ s₀}, Z q.1) → Σ s, Z s) :=
    (isEmbedding_sigmaMap Subtype.val_injective).mpr fun _ ↦ IsEmbedding.id
  have hr : range (Sigma.map Subtype.val (fun _ x ↦ x) :
      (Σ q : {s // s ≠ s₀}, Z q.1) → Σ s, Z s) =
      (range (Sigma.mk s₀ : Z s₀ → Σ s, Z s))ᶜ := by
    ext ⟨s, x⟩
    constructor
    · rintro ⟨⟨q, y⟩, hy⟩ ⟨z, hz⟩
      exact q.2 ((congrArg Sigma.fst hy).trans (congrArg Sigma.fst hz).symm)
    · intro hx
      have hs : s ≠ s₀ := by
        rintro rfl
        exact hx ⟨x, rfl⟩
      exact ⟨⟨⟨s, hs⟩, x⟩, rfl⟩
  rw [← hr]
  exact emb_of_range he

/-- Across two covering steps the number of separated copies of `T` grows by at most two. -/
theorem cap_bound {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [T1Space B] [T1Space C] {t : T} (ht : Homog T t)
    (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : A ≼ B) (hBC : B ≼ C) (hcovAB : ∀ E : Set B, A ≼ E → (E ≼ A) ∨ (B ≼ E))
    (hcovBC : ∀ E : Set C, B ≼ E → (E ≼ B) ∨ (C ≼ E)) {k : ℕ} (hk : ¬ Cap T A k) :
    ¬ Cap T C (k + 2) := by
  classical
  have hex : ∃ k, ¬ Cap T A k := ⟨k, hk⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
      have := Nat.find_spec hex
      rw [h0] at this
      exact this (cap_zero T A)
  have hm1 : Cap T A m := not_not.mp (Nat.find_min hex (m := m) (by omega))
  have hm2 : ¬ Cap T A (m + 1) := hm ▸ Nat.find_spec hex
  have hB : ¬ Cap T B (m + 2) := not_cap_of_cover ht hscB hzdB hAB hcovAB hm1 hm2
  have hC : ¬ Cap T C (m + 3) := by
    by_cases hB1 : Cap T B (m + 1)
    · exact not_cap_of_cover ht hscC hzdC hBC hcovBC hB1 hB
    · exact fun hc ↦ not_cap_of_cover ht hscC hzdC hBC hcovBC (hm1.mono hAB) hB1
        (hc.of_le (by omega))
  have hle : m + 1 ≤ k := hm ▸ Nat.find_min' hex hk
  exact fun hc ↦ hC (hc.of_le (by omega))

end absorb

section normalform

variable {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)]

/-- The slot `(i, m)` is present for the multiplicity function `β` (`none` stands for `ω`). -/
def okSlot (β : ι → Option ℕ) (p : ι × ℕ) : Prop := ∀ n, β p.1 = some n → p.2 < n

/-- The disjoint sum of the spaces `S p.1` over the slots `p` satisfying `P`. -/
abbrev Slots (P : ι × ℕ → Prop) : Type _ := Σ p : {p : ι × ℕ // P p}, S p.1.1

/-- The normal form: the disjoint sum of `β i` copies of `S i` (`none` stands for `ω`). -/
abbrev NF (β : ι → Option ℕ) : Type _ := Slots S (okSlot β)

theorem Slots.mono {P Q : ι × ℕ → Prop} (h : ∀ p, P p → Q p) : Slots S P ≼ Slots S Q :=
  ⟨Sigma.map (fun p ↦ (⟨p.1, h p.1 p.2⟩ : {p : ι × ℕ // Q p})) fun _ x ↦ x,
    (isEmbedding_sigmaMap (f₁ := fun p : {p : ι × ℕ // P p} ↦ (⟨p.1, h p.1 p.2⟩ :
      {p : ι × ℕ // Q p})) (σ := fun p ↦ S p.1.1) (τ := fun p ↦ S p.1.1)
      fun _ _ hpq ↦ by
        have h' := congrArg Subtype.val hpq
        exact Subtype.ext h').mpr fun _ ↦ IsEmbedding.id⟩

/-- A column of multiplicity at least `n` contains `n` separated copies. -/
theorem cap_column {β : ι → Option ℕ} {i : ι} {n : ℕ} (h : ∀ m, β i = some m → n ≤ m) :
    Cap (S i) (NF S β) n :=
  ⟨Sigma.map (fun a : Fin n ↦
      (⟨(i, a.1), fun m hm ↦ a.2.trans_le (h m hm)⟩ : {p : ι × ℕ // okSlot β p}))
      fun _ x ↦ x,
    (isEmbedding_sigmaMap (f₁ := fun a : Fin n ↦
      (⟨(i, a.1), fun m hm ↦ a.2.trans_le (h m hm)⟩ : {p : ι × ℕ // okSlot β p}))
      (σ := fun _ ↦ S i) (τ := fun p ↦ S p.1.1) fun _ _ hab ↦
      Fin.ext (congrArg (fun p : {p : ι × ℕ // okSlot β p} ↦ p.1.2) hab)).mpr
      fun _ ↦ IsEmbedding.id⟩

/-- A normal form containing arbitrarily many separated copies of `S i` has an `ω`-column of a
space containing `S i`, or a slot containing two separated copies of `S i`. -/
theorem exists_absorbing [Fintype ι] {β : ι → Option ℕ} {i : ι} {t : S i}
    (ht : Homog (S i) t) (h : ∀ k, Cap (S i) (NF S β) k) :
    (∃ j, β j = none ∧ (S i ≼ S j)) ∨
      ∃ p : {p : ι × ℕ // okSlot β p}, Cap (S i) (S p.1.1) 2 := by
  classical
  set N := ∑ j, (β j).getD 0 with hN
  obtain ⟨g, hg⟩ := h (Fintype.card ι * N + 1)
  by_cases hω : ∃ a, β (g ⟨a, t⟩).1.1.1 = none
  · obtain ⟨a, ha⟩ := hω
    refine Or.inl ⟨_, ha, ?_⟩
    have h1 : Cap (S i) (S (g ⟨a, t⟩).1.1.1) 1 :=
      cap_sigma_slot ht hg (g ⟨a, t⟩).1 {a}
        (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]) (by simp)
    exact emb_fin_one.trans h1
  · simp only [not_exists] at hω
    have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin (Fintype.card ι * N + 1))),
        (g ⟨a, t⟩).1.1 ∈ (Finset.univ ×ˢ Finset.range N : Finset (ι × ℕ)) := by
      intro a _
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp (hω a)
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
      have h1 := (g ⟨a, t⟩).1.2 n hn
      have h2 : n ≤ N := by
        have := Finset.single_le_sum (f := fun j ↦ (β j).getD 0) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (g ⟨a, t⟩).1.1.1)
        simpa [hn] using this
      omega
    obtain ⟨a, -, b, -, hab, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
    refine Or.inr ⟨(g ⟨a, t⟩).1, cap_sigma_slot ht hg (g ⟨a, t⟩).1 {a, b} (fun k hk ↦ ?_)
      (by rw [Finset.card_pair hab])⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · rw [Finset.mem_singleton.mp hk]
      exact (Subtype.ext heq).symm

/-- A normal form with an `ω`-column of `S j` absorbs every space that embeds in `S j`. -/
theorem absorb_omega {β : ι → Option ℕ} {j : ι} (hj : β j = none) {T : Type*}
    [TopologicalSpace T] (hT : T ≼ S j) : NF S β ⊕ T ≼ NF S β := by
  classical
  let p₀ : {p : ι × ℕ // okSlot β p} := ⟨(j, 0), fun n hn ↦ by
    have hn' : β j = some n := hn
    rw [hj] at hn'
    cases hn'⟩
  let sh : {p : ι × ℕ // okSlot β p} → {p : ι × ℕ // okSlot β p} := fun p ↦
    ⟨(p.1.1, if p.1.1 = j then p.1.2 + 1 else p.1.2), fun n hn ↦ by
      have hn' : β p.1.1 = some n := hn
      by_cases hp : p.1.1 = j
      · rw [hp, hj] at hn'
        cases hn'
      · have := p.2 n hn'
        simpa [hp] using this⟩
  have hsh : Function.Injective sh := by
    intro p q hpq
    have h1' : (sh p).1.1 = (sh q).1.1 :=
      congrArg (fun r : {p : ι × ℕ // okSlot β p} ↦ r.1.1) hpq
    have h2' : (sh p).1.2 = (sh q).1.2 :=
      congrArg (fun r : {p : ι × ℕ // okSlot β p} ↦ r.1.2) hpq
    have h1 : p.1.1 = q.1.1 := h1'
    have h2 : (if p.1.1 = j then p.1.2 + 1 else p.1.2) =
        if q.1.1 = j then q.1.2 + 1 else q.1.2 := h2'
    refine Subtype.ext (Prod.ext h1 ?_)
    rw [← h1] at h2
    by_cases hp : p.1.1 = j
    · rw [if_pos hp, if_pos hp] at h2
      omega
    · rw [if_neg hp, if_neg hp] at h2
      exact h2
  have he : IsEmbedding (Sigma.map sh (fun _ x ↦ x) : NF S β → NF S β) :=
    (isEmbedding_sigmaMap (f₁ := sh) (σ := fun p ↦ S p.1.1) (τ := fun p ↦ S p.1.1) hsh).mpr
      fun _ ↦ IsEmbedding.id
  have hO : IsClopen (range (@Sigma.mk _ (fun p : {p : ι × ℕ // okSlot β p} ↦ S p.1.1) p₀)) :=
    isClopen_range_sigmaMk
  refine absorb_of_compl hO (emb_set_of_forall_mem he _ ?_)
    (hT.trans (emb_set_of_forall_mem (IsEmbedding.sigmaMk
      (σ := fun p : {p : ι × ℕ // okSlot β p} ↦ S p.1.1) (i := p₀)) _
      fun x ↦ mem_range_self x))
  rintro ⟨p, x⟩ ⟨y, hy⟩
  have hpp : p₀ = sh p := congrArg Sigma.fst hy
  have h1' : p₀.1.1 = (sh p).1.1 := congrArg (fun r : {p : ι × ℕ // okSlot β p} ↦ r.1.1) hpp
  have h2' : p₀.1.2 = (sh p).1.2 := congrArg (fun r : {p : ι × ℕ // okSlot β p} ↦ r.1.2) hpp
  have h1 : j = p.1.1 := h1'
  have h2 : (0 : ℕ) = if p.1.1 = j then p.1.2 + 1 else p.1.2 := h2'
  rw [if_pos h1.symm] at h2
  omega

/-- **Absorption.** A normal form containing arbitrarily many separated copies of `S i` absorbs
one more copy of `S i`. -/
theorem absorb_of_cap [Fintype ι] [∀ i, T1Space (S i)] (t : ∀ i, S i)
    (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    {β : ι → Option ℕ} {i : ι} (h : ∀ k, Cap (S i) (NF S β) k) : NF S β ⊕ S i ≼ NF S β := by
  rcases exists_absorbing S (ht i) h with ⟨j, hj, hij⟩ | ⟨p, hp⟩
  · exact absorb_omega S hj hij
  · exact absorb_sigma (Z := fun p : {p : ι × ℕ // okSlot β p} ↦ S p.1.1) p
      (absorb_of_cap_two (ht i) (ht p.1.1) (hzd p.1.1) hp)

/-- Splitting off the last slot of a finite column. -/
theorem split_slot [DecidableEq ι] {β : ι → Option ℕ} {i : ι} {n : ℕ}
    (hi : β i = some (n + 1)) : NF S β ≼ NF S (Function.update β i (some n)) ⊕ S i := by
  let p₀ : {p : ι × ℕ // okSlot β p} := ⟨(i, n), fun m hm ↦ by
    have hm' : β i = some m := hm
    rw [hi] at hm'
    have := Option.some.inj hm'
    show n < m
    omega⟩
  have hO : IsClopen (range (@Sigma.mk _ (fun p : {p : ι × ℕ // okSlot β p} ↦ S p.1.1) p₀)) :=
    isClopen_range_sigmaMk
  have h1 : (range (@Sigma.mk _ (fun p : {p : ι × ℕ // okSlot β p} ↦ S p.1.1) p₀)) ≼ S i :=
    emb_of_range IsEmbedding.sigmaMk
  have key : ∀ q : {q : {p : ι × ℕ // okSlot β p} // q ≠ p₀},
      okSlot (Function.update β i (some n)) q.1.1 := by
    rintro ⟨⟨⟨a, m⟩, hp⟩, hq⟩ k hk
    have hk' : Function.update β i (some n) a = some k := hk
    show m < k
    by_cases ha : a = i
    · rw [ha, Function.update_self] at hk'
      have hmn : m < n + 1 := hp (n + 1) (by show β a = some (n + 1); rw [ha]; exact hi)
      have hne : m ≠ n := fun hmn' ↦ hq (Subtype.ext (Prod.ext ha hmn'))
      have := Option.some.inj hk'
      omega
    · rw [Function.update_of_ne ha] at hk'
      exact hp k hk'
  have h3 : (Σ q : {q : {p : ι × ℕ // okSlot β p} // q ≠ p₀}, S q.1.1.1) ≼
      NF S (Function.update β i (some n)) :=
    ⟨Sigma.map (fun q ↦ (⟨q.1.1, key q⟩ :
        {p : ι × ℕ // okSlot (Function.update β i (some n)) p})) fun _ x ↦ x,
      (isEmbedding_sigmaMap (f₁ := fun q : {q : {p : ι × ℕ // okSlot β p} // q ≠ p₀} ↦
        (⟨q.1.1, key q⟩ : {p : ι × ℕ // okSlot (Function.update β i (some n)) p}))
        (σ := fun q ↦ S q.1.1.1) (τ := fun p ↦ S p.1.1) fun _ _ hqq ↦ by
          have h' := congrArg Subtype.val hqq
          exact Subtype.ext (Subtype.ext h')).mpr fun _ ↦ IsEmbedding.id⟩
  have h2 := (compl_slot_emb (Z := fun p : {p : ι × ℕ // okSlot β p} ↦ S p.1.1) p₀).trans h3
  exact ((emb_sum_of_isClopen hO).trans (Emb.sum h1 h2)).trans
    (Emb.of_homeomorph (Homeomorph.sumComm _ _))

/-- **Removing a finite column.** If a normal form contains arbitrarily many separated copies of
`S i` and the multiplicity of `S i` is finite, the column of `S i` can be removed. -/
theorem drop_column [Fintype ι] [DecidableEq ι] [∀ i, T1Space (S i)] (t : ∀ i, S i)
    (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) {i : ι} (n : ℕ) :
    ∀ β : ι → Option ℕ, β i = some n → (∀ k, Cap (S i) (NF S β) k) →
      NF S β ≼ NF S (Function.update β i (some 0)) := by
  induction n with
  | zero =>
    intro β hi _
    have hβ : Function.update β i (some 0) = β := by rw [← hi, Function.update_eq_self]
    rw [hβ]
    exact Emb.refl _
  | succ n ih =>
    intro β hi h
    have hsplit := split_slot S hi
    have hcap : ∀ k, Cap (S i) (NF S (Function.update β i (some n))) k := by
      intro k
      rcases cap_sum (ht i) (a := k) (b := 1) ((h (k + 1 + 1)).mono hsplit) with h' | h'
      · exact h'.of_le (Nat.le_succ k)
      · exact absurd h' (hone i)
    have habs := absorb_of_cap S t ht hzd hcap
    have hih := ih (Function.update β i (some n)) (Function.update_self ..) hcap
    rw [Function.update_idem] at hih
    exact (hsplit.trans habs).trans hih

/-- Every normal form is equivalent to one in which every nonempty finite column belongs to a
space of bounded capacity. -/
theorem exists_reduced [Fintype ι] [∀ i, T1Space (S i)] (t : ∀ i, S i)
    (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (β : ι → Option ℕ) (s : Finset ι) :
    ∃ β' : ι → Option ℕ, (NF S β ≼ NF S β') ∧ (NF S β' ≼ NF S β) ∧
      ∀ i ∈ s, ∀ n, β' i = some (n + 1) → ∃ k, ¬ Cap (S i) (NF S β) k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨β, Emb.refl _, Emb.refl _, by simp⟩
  | insert a s _ ih =>
    obtain ⟨β', h1, h2, h3⟩ := ih
    by_cases hbad : (∃ n, β' a = some (n + 1)) ∧ ∀ k, Cap (S a) (NF S β) k
    · obtain ⟨⟨n, hn⟩, hcap⟩ := hbad
      refine ⟨Function.update β' a (some 0), h1.trans (drop_column S t ht hzd hone (n + 1) β'
        hn fun k ↦ (hcap k).mono h1), ?_, ?_⟩
      · refine (Slots.mono S fun p hp m hm ↦ ?_).trans h2
        by_cases hpa : p.1 = a
        · have := hp 0 (by rw [hpa, Function.update_self])
          omega
        · exact hp m (by rw [Function.update_of_ne hpa]; exact hm)
      · intro i hi m hm
        by_cases hia : i = a
        · rw [hia, Function.update_self] at hm
          cases hm
        · rw [Function.update_of_ne hia] at hm
          exact h3 i ((Finset.mem_insert.mp hi).resolve_left hia) m hm
    · refine ⟨β', h1, h2, fun i hi m hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · by_contra hcon
        simp only [not_exists, not_not] at hcon
        exact hbad ⟨⟨m, hm⟩, hcon⟩
      · exact h3 i hi m hm

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- **Bounded multiplicities between two covering steps (conditional on a normal form).**
Let `S i` be finitely many spaces as in the header of this file, let `A ≼ B ≼ C` be two
covering steps (no subspace strictly between), with `B` and `C` scattered `T₁` spaces with bases
of clopen sets, and assume that every subspace of `C` is equivalent to a normal form `NF S β`.
Then there is a bound `M` such that every subspace `E` of `C` containing a copy of `A` is
equivalent to a normal form all of whose finite multiplicities are at most `M`. -/
theorem interval_bound [Fintype ι] [∀ i, T1Space (S i)] [T1Space B] [T1Space C]
    (t : ∀ i, S i) (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : A ≼ B) (hBC : B ≼ C) (hcovAB : ∀ E : Set B, A ≼ E → (E ≼ A) ∨ (B ≼ E))
    (hcovBC : ∀ E : Set C, B ≼ E → (E ≼ B) ∨ (C ≼ E))
    (hNF : ∀ E : Set C, ∃ β : ι → Option ℕ, (E ≼ NF S β) ∧ (NF S β ≼ E)) :
    ∃ M : ℕ, ∀ E : Set C, A ≼ E → ∃ β : ι → Option ℕ,
      (∀ i n, β i = some n → n ≤ M) ∧ (E ≼ NF S β) ∧ (NF S β ≼ E) := by
  classical
  let kk : ι → ℕ := fun i ↦ if h : ∃ k, ¬ Cap (S i) A k then Nat.find h else 0
  refine ⟨∑ i, (kk i + 2), fun E hAE ↦ ?_⟩
  obtain ⟨β, hE1, hE2⟩ := hNF E
  obtain ⟨β', h1, h2, h3⟩ := exists_reduced S t ht hzd hone β Finset.univ
  refine ⟨β', fun i n hn ↦ ?_, hE1.trans h1, h2.trans hE2⟩
  rcases n with _ | n
  · exact Nat.zero_le _
  obtain ⟨k, hk⟩ := h3 i (Finset.mem_univ i) n hn
  have hA : ∃ k, ¬ Cap (S i) A k := ⟨k, fun hc ↦ hk (hc.mono (hAE.trans hE1))⟩
  have hC : ¬ Cap (S i) C (kk i + 2) := by
    have hkk : kk i = Nat.find hA := dif_pos hA
    rw [hkk]
    exact cap_bound (ht i) hscB hzdB hscC hzdC hAB hBC hcovAB hcovBC (Nat.find_spec hA)
  have hcol : Cap (S i) C (n + 1) :=
    ((cap_column S fun m hm ↦ by rw [hn] at hm; exact (Option.some.inj hm).le).mono
      (h2.trans hE2)).mono (emb_subtype E)
  have hlt : n + 1 < kk i + 2 := by
    by_contra hcon
    exact hC (hcol.of_le (by omega))
  exact hlt.le.trans (Finset.single_le_sum (f := fun i ↦ kk i + 2) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i))

/-- **Finitely many classes between two covering steps (conditional on a normal form).** Under
the hypotheses of `interval_bound`, finitely many normal forms represent, up to mutual
embeddability, all subspaces of `C` that contain a copy of `A`. -/
theorem finite_interval [Fintype ι] [∀ i, T1Space (S i)] [T1Space B] [T1Space C]
    (t : ∀ i, S i) (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : A ≼ B) (hBC : B ≼ C) (hcovAB : ∀ E : Set B, A ≼ E → (E ≼ A) ∨ (B ≼ E))
    (hcovBC : ∀ E : Set C, B ≼ E → (E ≼ B) ∨ (C ≼ E))
    (hNF : ∀ E : Set C, ∃ β : ι → Option ℕ, (E ≼ NF S β) ∧ (NF S β ≼ E)) :
    ∃ F : Finset (ι → Option ℕ), ∀ E : Set C, A ≼ E →
      ∃ β ∈ F, (E ≼ NF S β) ∧ (NF S β ≼ E) := by
  obtain ⟨M, hM⟩ := interval_bound S t ht hzd hone hscB hzdB hscC hzdC hAB hBC hcovAB hcovBC hNF
  have h0 : {o : Option ℕ | ∀ n, o = some n → n ≤ M}.Finite :=
    (((Set.finite_Iic M).image some).insert none).subset (by
      rintro (_ | n) h
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨n, h n rfl, rfl⟩)
  have hfin : {β : ι → Option ℕ | ∀ i n, β i = some n → n ≤ M}.Finite :=
    (Set.Finite.pi' fun _ : ι ↦ h0).subset fun β hβ i ↦ hβ i
  refine ⟨hfin.toFinset, fun E hE ↦ ?_⟩
  obtain ⟨β, hb, h⟩ := hM E hE
  exact ⟨β, hfin.mem_toFinset.mpr hb, h⟩

end normalform

section reals

open ScottishBook58

variable {ι : Type*} (S : ι → Type*) [∀ i, TopologicalSpace (S i)]

/-- A sequence of sets between `A` and `C`, any two of which with different indices are not
mutually embeddable in the order of the indices, cannot exist: if every sequence of sets between
`A` and `C` contains two mutually embeddable members, there is no strictly increasing sequence
starting at `A` below `C`. -/
theorem no_chain_of_pairs {A C : Set ℝ}
    (h : ∀ Es : ℕ → Set ℝ, (∀ k, (A ≼ Es k) ∧ (Es k ≼ C)) →
      ∃ i j, i < j ∧ (Es i ≼ Es j) ∧ (Es j ≼ Es i)) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ n, Lower (As n) (As (n + 1))) ∧ ∀ n, Lower (As n) C := by
  rintro ⟨As, h0, hstep, hC⟩
  have hmono : ∀ n m, n ≤ m → (As n ≼ As m) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact Emb.refl _
    | succ m _ ih => exact ih.trans (hstep m).1
  obtain ⟨i, j, hij, -, hji⟩ := h As fun k ↦ ⟨by
    rw [← h0]
    exact hmono 0 k (Nat.zero_le k), (hC k).1⟩
  exact (hstep i).2 ((hmono (i + 1) j hij).trans hji)

/-- **Finitely many classes between `A` and `C` (conditional on a normal form).** Let `A p B p C`
be sets of reals as in Problem 58, with `B` and `C` scattered with bases of clopen sets, and
assume the hypotheses of `finite_interval` on the family `S i`, in particular that every subspace
of `C` is equivalent to a normal form `NF S β`. Then every sequence of sets of reals between `A`
and `C` contains two mutually embeddable members; that is, the sets between `A` and `C` fall into
finitely many classes of mutual embeddability. -/
theorem exists_equiv_pair_of_normalForm [Fintype ι] [∀ i, T1Space (S i)] (t : ∀ i, S i)
    (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) {A B C : Set ℝ} (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : Precedes A B) (hBC : Precedes B C)
    (hNF : ∀ E : Set C, ∃ β : ι → Option ℕ, (E ≼ NF S β) ∧ (NF S β ≼ E))
    (Es : ℕ → Set ℝ) (hE : ∀ k, (A ≼ Es k) ∧ (Es k ≼ C)) :
    ∃ i j, i < j ∧ (Es i ≼ Es j) ∧ (Es j ≼ Es i) := by
  obtain ⟨F, hF⟩ := finite_interval S t ht hzd hone hscB hzdB hscC hzdC hAB.1.1 hBC.1.1
    (cover_of_precedes hAB) (cover_of_precedes hBC) hNF
  have hβ : ∀ n, ∃ β ∈ F, (Es n ≼ NF S β) ∧ (NF S β ≼ Es n) := by
    intro n
    obtain ⟨f, hf⟩ := (hE n).2
    have e1 : Es n ≼ range f := Emb.of_homeomorph hf.toHomeomorph
    have e2 : range f ≼ Es n := emb_of_range hf
    obtain ⟨β, hβF, h1, h2⟩ := hF (range f) ((hE n).1.trans e1)
    exact ⟨β, hβF, e1.trans h1, h2.trans e2⟩
  choose β hβF h1 h2 using hβ
  obtain ⟨n, m, hne, h⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (⟨β n, hβF n⟩ : F)
  have h' : β n = β m := congrArg Subtype.val h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨n, m, hlt, (h1 n).trans (h' ▸ h2 m), (h1 m).trans (h'.symm ▸ h2 n)⟩
  · exact ⟨m, n, hlt, (h1 m).trans (h'.symm ▸ h2 n), (h1 n).trans (h' ▸ h2 m)⟩

/-- **No infinite chain below `C` (conditional on a normal form).** Under the hypotheses of
`exists_equiv_pair_of_normalForm` there is no sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of
reals with `Aₙ < C` for all `n`. In particular the sets asked for in part (b) of the problem do
not exist with such a set `C`. -/
theorem no_chain_of_normalForm [Fintype ι] [∀ i, T1Space (S i)] (t : ∀ i, S i)
    (ht : ∀ i, Homog (S i) (t i))
    (hzd : ∀ (i : ι) (x : S i) (U : Set (S i)), U ∈ 𝓝 x →
      ∃ N : Set (S i), IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hone : ∀ i, ¬ Cap (S i) (S i) 2) {A B C : Set ℝ} (hscB : Scattered B)
    (hzdB : ∀ (x : B) (U : Set B), U ∈ 𝓝 x → ∃ N : Set B, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hscC : Scattered C)
    (hzdC : ∀ (x : C) (U : Set C), U ∈ 𝓝 x → ∃ N : Set C, IsClopen N ∧ x ∈ N ∧ N ⊆ U)
    (hAB : Precedes A B) (hBC : Precedes B C)
    (hNF : ∀ E : Set C, ∃ β : ι → Option ℕ, (E ≼ NF S β) ∧ (NF S β ≼ E)) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ n, Lower (As n) (As (n + 1))) ∧ ∀ n, Lower (As n) C :=
  no_chain_of_pairs
    (exists_equiv_pair_of_normalForm S t ht hzd hone hscB hzdB hscC hzdC hAB hBC hNF)

end reals

end Funktor.Open.P58
