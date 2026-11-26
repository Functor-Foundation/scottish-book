/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.IntervalCases

/-!
# Labellings of countable sets by back-and-forth constructions

Let `p` and `q` be two partitions of a countable set `X` into classes indexed by `ℕ`.

* `BackAndForth.exists_bijective_labelling_avoid`: if every class of each partition meets the
  complement of every finite union of classes of the other, there is a labelling `X → ℕ` that is a
  bijection onto `ℕ` on every class of `p` and on every class of `q` (equivalently, a decomposition
  of `X` into common transversals of the two partitions).
* `BackAndForth.exists_bijective_labelling`: the special case where every class of `p` meets every
  class of `q`.
* `BackAndForth.exists_spread_labelling`: if all classes are infinite, there is a labelling for
  which every class of `p` and every class of `q` contains every label.

Both are built from finite partial labellings, extended one task at a time
(`BackAndForth.exists_chain`; for admissible labellings `BackAndForth.exists_isAdm_task`, built
on `BackAndForth.functional_insert` and `BackAndForth.injOn_classes_insert`; for functional
ones `BackAndForth.exists_isFunc_task`, built on `BackAndForth.step_point_isFunc`). Every point is
labelled at some stage (`BackAndForth.exists_mem_of_task`). The limit of the chain is a labelling
(`BackAndForth.exists_label_of_chain`), bijective on the classes on which the chain is injective
(`BackAndForth.existsUnique_of_chain`). Used for Problem 47 of
the Scottish Book (axial permutations) and its variant `four`.
-/

@[expose] public section

namespace BackAndForth

open Finset

section Chain

variable {X : Type*}

/-- An increasing sequence of finite sets of pairs meeting a sequence of tasks, given that every
admissible set can be extended to meet any single task. -/
theorem exists_chain (P : Finset (X × ℕ) → Prop) (h0 : P ∅) (T : ℕ → Finset (X × ℕ) → Prop)
    (hstep : ∀ n S, P S → ∃ S', S ⊆ S' ∧ P S' ∧ T n S') :
    ∃ F : ℕ → Finset (X × ℕ), Monotone F ∧ (∀ n, P (F n)) ∧ ∀ n, T n (F (n + 1)) := by
  choose g hg1 hg2 hg3 using hstep
  obtain ⟨G, hGs⟩ : ∃ G : ℕ → {S // P S},
      ∀ n, G (n + 1) = ⟨g n (G n).1 (G n).2, hg2 n _ _⟩ :=
    ⟨fun n ↦ Nat.rec ⟨∅, h0⟩ (fun k S ↦ ⟨g k S.1 S.2, hg2 k S.1 S.2⟩) n, fun _ ↦ rfl⟩
  refine ⟨fun n ↦ (G n).1, monotone_nat_of_le_succ fun n ↦ ?_, fun n ↦ (G n).2, fun n ↦ ?_⟩
  · show (G n).1 ⊆ (G (n + 1)).1
    rw [hGs n]
    exact hg1 n _ _
  · show T n (G (n + 1)).1
    rw [hGs n]
    exact hg3 n _ _

end Chain

section Col

variable {X : Type*} [DecidableEq X]

/-- Admissible partial labellings: functional, and injective on every class of `p` and of `q`. -/
def IsAdm (p q : X → ℕ) (S : Finset (X × ℕ)) : Prop :=
  (∀ x c c', (x, c) ∈ S → (x, c') ∈ S → c = c') ∧
    (∀ x x' c, (x, c) ∈ S → (x', c) ∈ S → p x = p x' → x = x') ∧
      (∀ x x' c, (x, c) ∈ S → (x', c) ∈ S → q x = q x' → x = x')

omit [DecidableEq X] in
lemma isAdm_swap {p q : X → ℕ} {S : Finset (X × ℕ)} (h : IsAdm p q S) : IsAdm q p S :=
  ⟨h.1, h.2.2, h.2.1⟩

omit [DecidableEq X] in
lemma isAdm_empty (p q : X → ℕ) : IsAdm p q ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Inserting a pair `(x, c)`, with `x` not yet labelled, into a functional finite set of pairs
keeps it functional. -/
lemma functional_insert {S : Finset (X × ℕ)} (hS : ∀ y d d', (y, d) ∈ S → (y, d') ∈ S → d = d')
    {x : X} (hx : ∀ c', (x, c') ∉ S) (c : ℕ) :
    ∀ y d d', (y, d) ∈ insert (x, c) S → (y, d') ∈ insert (x, c) S → d = d' := by
  intro y d d' hy hy'
  rcases mem_insert.1 hy with h | h <;> rcases mem_insert.1 hy' with h' | h'
  · rw [Prod.mk.injEq] at h h'
    rw [h.2, h'.2]
  · rw [Prod.mk.injEq] at h
    rw [h.1] at h'
    exact absurd h' (hx _)
  · rw [Prod.mk.injEq] at h'
    rw [h'.1] at h
    exact absurd h (hx _)
  · exact hS y d d' h h'

/-- Inserting a pair `(x, c)` into a finite set of pairs injective on every class of `p` keeps it
so, provided no point of the class of `x` already carries the label `c`. -/
lemma injOn_classes_insert {ι : Type*} {p : X → ι} {S : Finset (X × ℕ)}
    (hS : ∀ y y' d, (y, d) ∈ S → (y', d) ∈ S → p y = p y' → y = y') {x : X} {c : ℕ}
    (hp : ∀ x', (x', c) ∈ S → p x' ≠ p x) :
    ∀ y y' d, (y, d) ∈ insert (x, c) S → (y', d) ∈ insert (x, c) S → p y = p y' → y = y' := by
  intro y y' d hy hy' hyy
  rcases mem_insert.1 hy with h | h <;> rcases mem_insert.1 hy' with h' | h'
  · rw [Prod.mk.injEq] at h h'
    rw [h.1, h'.1]
  · rw [Prod.mk.injEq] at h
    rw [h.1] at hyy
    rw [h.2] at h'
    exact absurd hyy.symm (hp y' h')
  · rw [Prod.mk.injEq] at h'
    rw [h'.1] at hyy
    rw [h'.2] at h
    exact absurd hyy (hp y h)
  · exact hS y y' d h h' hyy

lemma isAdm_insert {p q : X → ℕ} {S : Finset (X × ℕ)} (hS : IsAdm p q S) {x : X} {c : ℕ}
    (hx : ∀ c', (x, c') ∉ S) (hp : ∀ x', (x', c) ∈ S → p x' ≠ p x)
    (hq : ∀ x', (x', c) ∈ S → q x' ≠ q x) : IsAdm p q (insert (x, c) S) :=
  ⟨functional_insert hS.1 hx c, injOn_classes_insert hS.2.1 hp, injOn_classes_insert hS.2.2 hq⟩

omit [DecidableEq X] in
lemma not_mem_fresh (S : Finset (X × ℕ)) (x : X) : (x, S.sup Prod.snd + 1) ∉ S := by
  intro h
  have := le_sup (f := Prod.snd) h
  simp only at this
  omega

/-- Assigning a point. -/
lemma step_point {p q : X → ℕ} {S : Finset (X × ℕ)} (hS : IsAdm p q S) (x : X) :
    ∃ S', S ⊆ S' ∧ IsAdm p q S' ∧ ∃ c, (x, c) ∈ S' := by
  by_cases h : ∃ c, (x, c) ∈ S
  · exact ⟨S, subset_rfl, hS, h⟩
  · push Not at h
    have hf : ∀ x', (x', S.sup Prod.snd + 1) ∉ S := fun x' ↦ not_mem_fresh S x'
    exact ⟨insert (x, S.sup Prod.snd + 1) S, subset_insert _ _,
      isAdm_insert hS h (fun x' hx' ↦ absurd hx' (hf x')) (fun x' hx' ↦ absurd hx' (hf x')),
      _, mem_insert_self _ _⟩

/-- Giving the label `c` to a point of the `p`-class `a`, when every `p`-class avoids every finite
set of `q`-classes. -/
lemma step_class_avoid {p q : X → ℕ} (hpq : ∀ a (B : Finset ℕ), ∃ x, p x = a ∧ q x ∉ B)
    {S : Finset (X × ℕ)} (hS : IsAdm p q S) (a c : ℕ) :
    ∃ S', S ⊆ S' ∧ IsAdm p q S' ∧ ∃ x, p x = a ∧ (x, c) ∈ S' := by
  by_cases h : ∃ x, p x = a ∧ (x, c) ∈ S
  · exact ⟨S, subset_rfl, hS, h⟩
  · push Not at h
    set B : Finset ℕ := (S.image fun z ↦ q z.1) with hB
    obtain ⟨x, hxa, hxb⟩ := hpq a B
    refine ⟨insert (x, c) S, subset_insert _ _, isAdm_insert hS (fun c' hc' ↦ ?_)
      (fun x' hx' hpx ↦ ?_) (fun x' hx' hqx ↦ ?_), x, hxa, mem_insert_self _ _⟩
    · exact hxb (hB ▸ mem_image.2 ⟨(x, c'), hc', rfl⟩)
    · exact h x' (hpx.trans hxa) hx'
    · exact hxb (hB ▸ mem_image.2 ⟨(x', c), hx', hqx⟩)

/-- The tasks: assign `e k`; give label `c` in `p`-class `a`; give label `c` in `q`-class `b`. -/
def Task (e : ℕ → X) (p q : X → ℕ) (n : ℕ) (S : Finset (X × ℕ)) : Prop :=
  (n.unpair.1 = 0 → ∃ c, (e n.unpair.2, c) ∈ S) ∧
    (n.unpair.1 = 1 → ∃ x, p x = n.unpair.2.unpair.1 ∧ (x, n.unpair.2.unpair.2) ∈ S) ∧
      (n.unpair.1 = 2 → ∃ x, q x = n.unpair.2.unpair.1 ∧ (x, n.unpair.2.unpair.2) ∈ S)

/-- One task at a time: every admissible set can be extended to an admissible set meeting the
`n`-th task, when every class of each partition avoids every finite set of classes of the other. -/
lemma exists_isAdm_task (e : ℕ → X) {p q : X → ℕ}
    (hpq : ∀ a (B : Finset ℕ), ∃ x, p x = a ∧ q x ∉ B)
    (hqp : ∀ b (B : Finset ℕ), ∃ x, q x = b ∧ p x ∉ B) (n : ℕ) {S : Finset (X × ℕ)}
    (hS : IsAdm p q S) : ∃ S', S ⊆ S' ∧ IsAdm p q S' ∧ Task e p q n S' := by
  rcases Nat.lt_or_ge n.unpair.1 3 with hk | hk
  · interval_cases hk' : n.unpair.1
    · obtain ⟨S', h1, h2, h3⟩ := step_point hS (e n.unpair.2)
      exact ⟨S', h1, h2, fun _ ↦ h3, by omega, by omega⟩
    · obtain ⟨S', h1, h2, h3⟩ := step_class_avoid hpq hS n.unpair.2.unpair.1 n.unpair.2.unpair.2
      exact ⟨S', h1, h2, by omega, fun _ ↦ h3, by omega⟩
    · obtain ⟨S', h1, h2, h3⟩ := step_class_avoid hqp (isAdm_swap hS) n.unpair.2.unpair.1
        n.unpair.2.unpair.2
      exact ⟨S', h1, isAdm_swap h2, by omega, by omega, fun _ ↦ h3⟩
  · exact ⟨S, subset_rfl, hS, by omega, by omega, by omega⟩

omit [DecidableEq X] in
/-- A sequence of finite sets of pairs meeting the tasks for a surjection `e : ℕ → X` labels every
point at some stage. -/
lemma exists_mem_of_task {e : ℕ → X} (he : Function.Surjective e) {p q : X → ℕ}
    {F : ℕ → Finset (X × ℕ)} (htask : ∀ n, Task e p q n (F (n + 1))) (x : X) :
    ∃ n c, (x, c) ∈ F n := by
  obtain ⟨k, rfl⟩ := he x
  obtain ⟨c, hc⟩ := (htask (Nat.pair 0 k)).1 (by simp)
  exact ⟨_, c, by simpa using hc⟩

omit [DecidableEq X] in
/-- The limit of an increasing chain of functional finite sets of pairs covering `X` is a
function `C : X → ℕ`: every point gets its label `C x` at some stage, and only that label. -/
lemma exists_label_of_chain {F : ℕ → Finset (X × ℕ)} (hmono : Monotone F)
    (hfun : ∀ n x c c', (x, c) ∈ F n → (x, c') ∈ F n → c = c')
    (hcov : ∀ x, ∃ n c, (x, c) ∈ F n) :
    ∃ C : X → ℕ, (∀ x, ∃ n, (x, C x) ∈ F n) ∧ ∀ x n c, (x, c) ∈ F n → c = C x := by
  choose N C hNC using hcov
  exact ⟨C, fun x ↦ ⟨N x, hNC x⟩, fun x n c h ↦ hfun (max n (N x)) x c (C x)
    (hmono (le_max_left _ _) h) (hmono (le_max_right _ _) (hNC x))⟩

omit [DecidableEq X] in
/-- In the limit `C` of an increasing chain of finite sets of pairs injective on the classes of
`p`, a label `c` met in the class `a` at some stage is met there exactly once. -/
lemma existsUnique_of_chain {F : ℕ → Finset (X × ℕ)} (hmono : Monotone F) {C : X → ℕ}
    (hC : ∀ x, ∃ n, (x, C x) ∈ F n) (hCu : ∀ x n c, (x, c) ∈ F n → c = C x) {p : X → ℕ}
    (hinj : ∀ n x x' c, (x, c) ∈ F n → (x', c) ∈ F n → p x = p x' → x = x') {a c : ℕ}
    (h : ∃ x n, p x = a ∧ (x, c) ∈ F n) : ∃! x, p x = a ∧ C x = c := by
  obtain ⟨x, n, hxa, hx⟩ := h
  refine ⟨x, ⟨hxa, (hCu x n c hx).symm⟩, fun y ⟨hya, hyc⟩ ↦ ?_⟩
  obtain ⟨m, hy⟩ := hC y
  rw [hyc] at hy
  exact hinj (max m n) y x c (hmono (le_max_left _ _) hy) (hmono (le_max_right _ _) hx)
    (hya.trans hxa.symm)

/-- **Labelling bijective on the classes of two partitions**, when every class of each partition
meets the complement of every finite union of classes of the other. -/
theorem exists_bijective_labelling_avoid (e : ℕ → X) (he : Function.Surjective e) (p q : X → ℕ)
    (hpq : ∀ a (B : Finset ℕ), ∃ x, p x = a ∧ q x ∉ B)
    (hqp : ∀ b (B : Finset ℕ), ∃ x, q x = b ∧ p x ∉ B) :
    ∃ col : X → ℕ, (∀ a c, ∃! x, p x = a ∧ col x = c) ∧ (∀ b c, ∃! x, q x = b ∧ col x = c) := by
  obtain ⟨F, hmono, hadm, htask⟩ := exists_chain (IsAdm p q) (isAdm_empty p q) (Task e p q)
    (fun n _ hS ↦ exists_isAdm_task e hpq hqp n hS)
  obtain ⟨C, hC, hCu⟩ :=
    exists_label_of_chain hmono (fun n ↦ (hadm n).1) (exists_mem_of_task he htask)
  refine ⟨C, fun a c ↦ existsUnique_of_chain hmono hC hCu (fun n ↦ (hadm n).2.1) ?_,
    fun b c ↦ existsUnique_of_chain hmono hC hCu (fun n ↦ (hadm n).2.2) ?_⟩
  · obtain ⟨x, hxa, hx⟩ := (htask (Nat.pair 1 (Nat.pair a c))).2.1 (by simp)
    simp only [Nat.unpair_pair] at hxa hx
    exact ⟨x, _, hxa, hx⟩
  · obtain ⟨x, hxb, hx⟩ := (htask (Nat.pair 2 (Nat.pair b c))).2.2 (by simp)
    simp only [Nat.unpair_pair] at hxb hx
    exact ⟨x, _, hxb, hx⟩

/-- **Labelling bijective on the classes of two partitions** whose classes all meet. -/
theorem exists_bijective_labelling (e : ℕ → X) (he : Function.Surjective e) (p q : X → ℕ)
    (hpq : ∀ a b, ∃ x, p x = a ∧ q x = b) :
    ∃ col : X → ℕ, (∀ a c, ∃! x, p x = a ∧ col x = c) ∧ (∀ b c, ∃! x, q x = b ∧ col x = c) := by
  have avoid : ∀ (p q : X → ℕ), (∀ a b, ∃ x, p x = a ∧ q x = b) →
      ∀ a (B : Finset ℕ), ∃ x, p x = a ∧ q x ∉ B := fun p q h a B ↦ by
    obtain ⟨x, hxa, hxb⟩ := h a (B.sup id + 1)
    refine ⟨x, hxa, fun hm ↦ ?_⟩
    have := le_sup (f := id) hm
    rw [hxb] at this
    simp only [id] at this
    omega
  exact exists_bijective_labelling_avoid e he p q (avoid p q hpq)
    (avoid q p fun b a ↦ (hpq a b).imp fun _ h ↦ ⟨h.2, h.1⟩)

end Col

section Spread

variable {X : Type*} [DecidableEq X]

/-- Functional finite sets of pairs. -/
def IsFunc (S : Finset (X × ℕ)) : Prop := ∀ x c c', (x, c) ∈ S → (x, c') ∈ S → c = c'

omit [DecidableEq X] in
lemma isFunc_empty : IsFunc (∅ : Finset (X × ℕ)) := by simp [IsFunc]

lemma isFunc_insert {S : Finset (X × ℕ)} (hS : IsFunc S) {x : X} (hx : ∀ c', (x, c') ∉ S) (c : ℕ) :
    IsFunc (insert (x, c) S) :=
  functional_insert hS hx c

/-- Some unassigned point of an infinite set. -/
lemma exists_fresh {A : Set X} (hA : A.Infinite) (S : Finset (X × ℕ)) :
    ∃ x ∈ A, ∀ c, (x, c) ∉ S := by
  obtain ⟨x, hxA, hx⟩ := hA.exists_notMem_finset (S.image Prod.fst)
  exact ⟨x, hxA, fun c hc ↦ hx (mem_image.2 ⟨(x, c), hc, rfl⟩)⟩

lemma step_spread {p : X → ℕ} (hp : ∀ a, {x | p x = a}.Infinite) {S : Finset (X × ℕ)}
    (hS : IsFunc S) (a c : ℕ) : ∃ S', S ⊆ S' ∧ IsFunc S' ∧ ∃ x, p x = a ∧ (x, c) ∈ S' := by
  obtain ⟨x, hxa, hx⟩ := exists_fresh (hp a) S
  exact ⟨insert (x, c) S, subset_insert _ _, isFunc_insert hS hx c, x, hxa, mem_insert_self _ _⟩

/-- Assigning a point, keeping a finite set of pairs functional. -/
lemma step_point_isFunc {S : Finset (X × ℕ)} (hS : IsFunc S) (x : X) :
    ∃ S', S ⊆ S' ∧ IsFunc S' ∧ ∃ c, (x, c) ∈ S' := by
  by_cases h : ∃ c, (x, c) ∈ S
  · exact ⟨S, subset_rfl, hS, h⟩
  · push Not at h
    exact ⟨insert (x, 0) S, subset_insert _ _, isFunc_insert hS h 0, 0, mem_insert_self _ _⟩

/-- One task at a time: every functional finite set of pairs can be extended to a functional one
meeting the `n`-th task, when all classes of `p` and of `q` are infinite. -/
lemma exists_isFunc_task (e : ℕ → X) {p q : X → ℕ} (hp : ∀ a, {x | p x = a}.Infinite)
    (hq : ∀ b, {x | q x = b}.Infinite) (n : ℕ) {S : Finset (X × ℕ)} (hS : IsFunc S) :
    ∃ S', S ⊆ S' ∧ IsFunc S' ∧ Task e p q n S' := by
  rcases Nat.lt_or_ge n.unpair.1 3 with hk | hk
  · interval_cases hk' : n.unpair.1
    · obtain ⟨S', h1, h2, h3⟩ := step_point_isFunc hS (e n.unpair.2)
      exact ⟨S', h1, h2, fun _ ↦ h3, by omega, by omega⟩
    · obtain ⟨S', h1, h2, h3⟩ := step_spread hp hS n.unpair.2.unpair.1 n.unpair.2.unpair.2
      exact ⟨S', h1, h2, by omega, fun _ ↦ h3, by omega⟩
    · obtain ⟨S', h1, h2, h3⟩ := step_spread hq hS n.unpair.2.unpair.1 n.unpair.2.unpair.2
      exact ⟨S', h1, h2, by omega, by omega, fun _ ↦ h3⟩
  · exact ⟨S, subset_rfl, hS, by omega, by omega, by omega⟩

/-- **A labelling spread over two partitions with infinite classes**: every class of `p` and
every class of `q` meets every label. -/
theorem exists_spread_labelling (e : ℕ → X) (he : Function.Surjective e) (p q : X → ℕ)
    (hp : ∀ a, {x | p x = a}.Infinite) (hq : ∀ b, {x | q x = b}.Infinite) :
    ∃ d : X → ℕ, (∀ a r, ∃ x, p x = a ∧ d x = r) ∧ (∀ b r, ∃ x, q x = b ∧ d x = r) := by
  obtain ⟨F, hmono, hfun, htask⟩ := exists_chain IsFunc isFunc_empty (Task e p q)
    (fun n _ hS ↦ exists_isFunc_task e hp hq n hS)
  obtain ⟨C, -, hCu⟩ := exists_label_of_chain hmono hfun (exists_mem_of_task he htask)
  refine ⟨C, fun a r ↦ ?_, fun b r ↦ ?_⟩
  · obtain ⟨x, hxa, hx⟩ := (htask (Nat.pair 1 (Nat.pair a r))).2.1 (by simp)
    simp only [Nat.unpair_pair] at hxa hx
    exact ⟨x, hxa, (hCu x _ r hx).symm⟩
  · obtain ⟨x, hxb, hx⟩ := (htask (Nat.pair 2 (Nat.pair b r))).2.2 (by simp)
    simp only [Nat.unpair_pair] at hxb hx
    exact ⟨x, hxb, (hCu x _ r hx).symm⟩

end Spread

end BackAndForth
