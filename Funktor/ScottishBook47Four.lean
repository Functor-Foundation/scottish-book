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
import FormalConjectures.ScottishBook.«47»
import FormalConjecturesForMathlib.Combinatorics.BackAndForth

/-!
# Scottish Book Problem 47, variant `four`: four axial permutations suffice, three do not

Proof of `ScottishBook47.scottish_book_47.variants.four` (Ehrenfeucht and
Grzegorek; our own argument).

* `BackAndForth.exists_bijective_labelling_avoid` (library): a labelling of a countable set
  bijective on the classes of two partitions, when every class of each partition meets the
  complement of every finite union of classes of the other.
* `three_axial_avoid`: hence `τ` is row-column-row when every row is sent outside every finite set
  of rows and every row is reached from outside every finite set of rows.
* `four_axial_of_cols`: if the rows `≥ m` are reached from infinitely many columns for every `m`,
  a first column move (a labelling bijective on columns, with every label sent arbitrarily high and
  arbitrarily large labels sent to every row) makes the rest row-column-row.
* `cols_or_rows`: this hypothesis holds for `σ` or for its transpose; otherwise an infinite quadrant
  `{(i, j) | i > M', j > M}` would be mapped injectively into a finite set.
* `not_three`: a product of at most three axial permutations is row-column-row or
  column-row-column. The involution `σ0` exchanging `(0, j) ↔ (1, 2j)`, `(i, 0) ↔ (2i, 1)`
  (`i, j ≥ 1`) and `(0, 0) ↔ (1, 1)` is neither: all points sent to row `0` come from row `1`, but
  `(1, 0)` is not sent to row `0` (and the same for columns).
-/

open ScottishBook47 BackAndForth Finset

namespace Funktor.ScottishBook47Four

/-- Three axial factors when every row avoids every finite set of target rows and back. -/
theorem three_axial_avoid (τ : Equiv.Perm (ℕ × ℕ))
    (h1 : ∀ a (B : Finset ℕ), ∃ x : ℕ × ℕ, x.1 = a ∧ (τ x).1 ∉ B)
    (h2 : ∀ b (B : Finset ℕ), ∃ x : ℕ × ℕ, (τ x).1 = b ∧ x.1 ∉ B) :
    ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length = 3 ∧ (∀ σ ∈ l, IsAxial σ) ∧ l.prod = τ := by
  obtain ⟨col, h1, h2⟩ := exists_bijective_labelling_avoid (Nat.pairEquiv.symm : ℕ → ℕ × ℕ)
    Nat.pairEquiv.symm.surjective Prod.fst (fun x ↦ (τ x).1) h1 h2
  have hb1 : Function.Bijective fun x : ℕ × ℕ ↦ (x.1, col x) := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨a, c⟩ ↦ ?_⟩
    · rw [Prod.mk.injEq] at hxy
      exact (h1 x.1 (col x)).unique ⟨rfl, rfl⟩ ⟨hxy.1.symm, hxy.2.symm⟩
    · obtain ⟨x, ⟨hxa, hxc⟩, -⟩ := h1 a c
      exact ⟨x, show (x.1, col x) = (a, c) by rw [hxa, hxc]⟩
  have hb2 : Function.Bijective fun x : ℕ × ℕ ↦ ((τ x).1, col x) := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨a, c⟩ ↦ ?_⟩
    · rw [Prod.mk.injEq] at hxy
      exact (h2 (τ x).1 (col x)).unique ⟨rfl, rfl⟩ ⟨hxy.1.symm, hxy.2.symm⟩
    · obtain ⟨x, ⟨hxa, hxc⟩, -⟩ := h2 a c
      exact ⟨x, show ((τ x).1, col x) = (a, c) by rw [hxa, hxc]⟩
  set E₁ : Equiv.Perm (ℕ × ℕ) := Equiv.ofBijective _ hb1 with hE₁
  set E₂ : Equiv.Perm (ℕ × ℕ) := Equiv.ofBijective _ hb2 with hE₂
  have e1 : ∀ x, E₁ x = (x.1, col x) := fun x ↦ rfl
  have e2 : ∀ x, E₂ x = ((τ x).1, col x) := fun x ↦ rfl
  refine ⟨[τ * E₂⁻¹, E₂ * E₁⁻¹, E₁], rfl, ?_, ?_⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · left
      intro y
      rw [Equiv.Perm.mul_apply]
      calc (τ (E₂⁻¹ y)).1 = (E₂ (E₂⁻¹ y)).1 := by rw [e2]
        _ = y.1 := by simp
    · right
      intro y
      rw [Equiv.Perm.mul_apply]
      calc (E₂ (E₁⁻¹ y)).2 = col (E₁⁻¹ y) := by rw [e2]
        _ = (E₁ (E₁⁻¹ y)).2 := by rw [e1]
        _ = y.2 := by simp
    · left
      intro y
      rw [e1]
  · simp [mul_assoc]

section FirstMove

variable (σ : Equiv.Perm (ℕ × ℕ))

/-- Tasks for the first (column) move: assign `e k`; put label `c` in column `j`; give label `c`
to a point sent to a row `≥ m`; give a label `≥ m` to a point sent to row `b`. -/
def Task4 (e : ℕ → ℕ × ℕ) (n : ℕ) (S : Finset ((ℕ × ℕ) × ℕ)) : Prop :=
  (n.unpair.1 = 0 → ∃ c, (e n.unpair.2, c) ∈ S) ∧
    (n.unpair.1 = 1 → ∃ x : ℕ × ℕ, x.2 = n.unpair.2.unpair.1 ∧ (x, n.unpair.2.unpair.2) ∈ S) ∧
      (n.unpair.1 = 2 → ∃ x, (x, n.unpair.2.unpair.1) ∈ S ∧ n.unpair.2.unpair.2 ≤ (σ x).1) ∧
        (n.unpair.1 = 3 → ∃ x d, (σ x).1 = n.unpair.2.unpair.1 ∧ n.unpair.2.unpair.2 ≤ d ∧
          (x, d) ∈ S)

lemma infinite_col (j : ℕ) : {x : ℕ × ℕ | x.2 = j}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun c : ℕ ↦ (c, j))
    (fun _ _ h ↦ (Prod.mk.inj h).1) (fun _ ↦ rfl)

lemma infinite_preimage_row (b : ℕ) : {x : ℕ × ℕ | (σ x).1 = b}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun c : ℕ ↦ σ⁻¹ (b, c))
    (fun c c' h ↦ (Prod.mk.inj (σ⁻¹.injective h)).2) (fun c ↦ by simp)

/-- A labelling bijective on every column, with every label sent arbitrarily high and every target
row carrying arbitrarily large labels. -/
theorem exists_first_labelling
    (hC : ∀ m, {j : ℕ | ∃ y : ℕ × ℕ, y.2 = j ∧ m ≤ (σ y).1}.Infinite) :
    ∃ L : ℕ × ℕ → ℕ, (∀ j c, ∃! y : ℕ × ℕ, y.2 = j ∧ L y = c) ∧
      (∀ c m, ∃ y, L y = c ∧ m ≤ (σ y).1) ∧ (∀ b m, ∃ y, (σ y).1 = b ∧ m ≤ L y) := by
  set col : ℕ × ℕ → ℕ := Prod.snd
  set e : ℕ → ℕ × ℕ := ⇑Nat.pairEquiv.symm
  have he : Function.Surjective e := Nat.pairEquiv.symm.surjective
  obtain ⟨F, hmono, hadm, htask⟩ := exists_chain (IsAdm col col) (isAdm_empty col col)
    (Task4 σ e) (fun n S hS ↦ by
      rcases Nat.lt_or_ge n.unpair.1 4 with hk | hk
      · interval_cases hk' : n.unpair.1
        · obtain ⟨S', h1, h2, h3⟩ := step_point hS (e n.unpair.2)
          exact ⟨S', h1, h2, fun _ ↦ h3, by omega, by omega, by omega⟩
        · -- label `c` in column `j`
          set j := n.unpair.2.unpair.1
          set c := n.unpair.2.unpair.2
          by_cases h : ∃ x : ℕ × ℕ, x.2 = j ∧ (x, c) ∈ S
          · exact ⟨S, subset_rfl, hS, by omega, fun _ ↦ h, by omega, by omega⟩
          · push Not at h
            obtain ⟨y, hyj, hy⟩ := exists_fresh (infinite_col j) S
            have hp : ∀ x', (x', c) ∈ S → col x' ≠ col y := fun x' hx' he' ↦
              h x' (he'.trans hyj) hx'
            exact ⟨insert (y, c) S, subset_insert _ _, isAdm_insert hS hy hp hp, by omega,
              fun _ ↦ ⟨y, hyj, mem_insert_self _ _⟩, by omega, by omega⟩
        · -- label `c` sent to a row `≥ m`
          set c := n.unpair.2.unpair.1
          set m := n.unpair.2.unpair.2
          by_cases h : ∃ x, (x, c) ∈ S ∧ m ≤ (σ x).1
          · exact ⟨S, subset_rfl, hS, by omega, by omega, fun _ ↦ h, by omega⟩
          · obtain ⟨j, ⟨y, hyj, hym⟩, hj⟩ :=
              (hC m).exists_notMem_finset (S.image fun z ↦ z.1.2)
            have hy : ∀ c', (y, c') ∉ S := fun c' hc' ↦
              hj (mem_image.2 ⟨(y, c'), hc', hyj⟩)
            have hp : ∀ x', (x', c) ∈ S → col x' ≠ col y := fun x' hx' he' ↦
              hj (mem_image.2 ⟨(x', c), hx', he'.trans hyj⟩)
            exact ⟨insert (y, c) S, subset_insert _ _, isAdm_insert hS hy hp hp, by omega,
              by omega, fun _ ↦ ⟨y, mem_insert_self _ _, hym⟩, by omega⟩
        · -- a label `≥ m` on a point sent to row `b`
          set b := n.unpair.2.unpair.1
          set m := n.unpair.2.unpair.2
          obtain ⟨y, hyb, hy⟩ := exists_fresh (infinite_preimage_row σ b) S
          set d := max m (S.sup Prod.snd + 1)
          have hf : ∀ x', (x', d) ∉ S := fun x' hx' ↦ by
            have := le_sup (f := Prod.snd) hx'
            simp only at this
            omega
          have hp : ∀ x', (x', d) ∈ S → col x' ≠ col y := fun x' hx' ↦ absurd hx' (hf x')
          exact ⟨insert (y, d) S, subset_insert _ _, isAdm_insert hS hy hp hp, by omega,
            by omega, by omega, fun _ ↦ ⟨y, d, hyb, le_max_left _ _, mem_insert_self _ _⟩⟩
      · exact ⟨S, subset_rfl, hS, by omega, by omega, by omega, by omega⟩)
  have hassign : ∀ x, ∃ n c, (x, c) ∈ F n := by
    intro x
    obtain ⟨k, rfl⟩ := he x
    obtain ⟨c, hc⟩ := (htask (Nat.pair 0 k)).1 (by simp)
    exact ⟨_, c, by simpa using hc⟩
  choose N L hNL using hassign
  have huniq : ∀ x n c, (x, c) ∈ F n → c = L x := fun x n c h ↦
    (hadm (max n (N x))).1 x c (L x) (hmono (le_max_left _ _) h)
      (hmono (le_max_right _ _) (hNL x))
  refine ⟨L, fun j c ↦ ?_, fun c m ↦ ?_, fun b m ↦ ?_⟩
  · obtain ⟨x, hxj, hx⟩ := (htask (Nat.pair 1 (Nat.pair j c))).2.1 (by simp)
    simp only [Nat.unpair_pair] at hxj hx
    refine ⟨x, ⟨hxj, (huniq x _ c hx).symm⟩, fun y ⟨hyj, hyc⟩ ↦ ?_⟩
    have h1 := hmono (le_max_left (N y) (N x)) (hNL y)
    have h2 := hmono (le_max_right (N y) (N x)) (hNL x)
    rw [hyc] at h1
    rw [← (huniq x _ c hx)] at h2
    exact (hadm _).2.1 y x c h1 h2 (hyj.trans hxj.symm)
  · obtain ⟨x, hx, hxm⟩ := (htask (Nat.pair 2 (Nat.pair c m))).2.2.1 (by simp)
    simp only [Nat.unpair_pair] at hx hxm
    exact ⟨x, (huniq x _ c hx).symm, hxm⟩
  · obtain ⟨x, d, hxb, hdm, hx⟩ := (htask (Nat.pair 3 (Nat.pair b m))).2.2.2 (by simp)
    simp only [Nat.unpair_pair] at hxb hdm hx
    exact ⟨x, hxb, (huniq x _ d hx) ▸ hdm⟩

/-- **Four axial factors** when every set of rows `≥ m` is reached from infinitely many columns:
first a column move, then three factors. -/
theorem four_axial_of_cols
    (hC : ∀ m, {j : ℕ | ∃ y : ℕ × ℕ, y.2 = j ∧ m ≤ (σ y).1}.Infinite) :
    ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length ≤ 4 ∧ (∀ τ ∈ l, IsAxial τ) ∧ l.prod = σ := by
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_first_labelling σ hC
  have hb : Function.Bijective fun y : ℕ × ℕ ↦ (L y, y.2) := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨c, j⟩ ↦ ?_⟩
    · rw [Prod.mk.injEq] at hxy
      exact (hL1 x.2 (L x)).unique ⟨rfl, rfl⟩ ⟨hxy.2.symm, hxy.1.symm⟩
    · obtain ⟨y, ⟨hyj, hyc⟩, -⟩ := hL1 j c
      exact ⟨y, show (L y, y.2) = (c, j) by rw [hyj, hyc]⟩
  set K : Equiv.Perm (ℕ × ℕ) := Equiv.ofBijective _ hb
  have hK : ∀ y, K y = (L y, y.2) := fun y ↦ rfl
  have hτ : ∀ y, (σ * K⁻¹) (K y) = σ y := fun y ↦ by simp
  obtain ⟨l, hl3, hlax, hlp⟩ := three_axial_avoid (σ * K⁻¹)
    (fun a B ↦ by
      obtain ⟨y, hya, hym⟩ := hL2 a (B.sup id + 1)
      refine ⟨K y, by rw [hK, hya], fun hB ↦ ?_⟩
      rw [hτ] at hB
      have := le_sup (f := id) hB
      simp only [id] at this
      omega)
    (fun b B ↦ by
      obtain ⟨y, hyb, hym⟩ := hL3 b (B.sup id + 1)
      refine ⟨K y, by rw [hτ, hyb], fun hB ↦ ?_⟩
      rw [hK] at hB
      have := le_sup (f := id) hB
      simp only [id] at this
      omega)
  refine ⟨l ++ [K], by simp [hl3], fun τ hτ' ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hτ' with h | h
    · exact hlax τ h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inr fun y ↦ by rw [hK]
  · rw [List.prod_append, hlp, List.prod_singleton, inv_mul_cancel_right]

end FirstMove

section Transpose

/-- The transposition `(i, j) ↦ (j, i)`. -/
def tr : Equiv.Perm (ℕ × ℕ) := Equiv.prodComm ℕ ℕ

lemma tr_apply (x : ℕ × ℕ) : tr x = (x.2, x.1) := rfl

lemma tr_mul_tr : tr * tr = 1 := Equiv.ext fun _ ↦ rfl

lemma isAxial_conj {τ : Equiv.Perm (ℕ × ℕ)} (h : IsAxial τ) : IsAxial (tr * τ * tr) := by
  rcases h with h | h
  · exact Or.inr fun p ↦ by simp only [Equiv.Perm.mul_apply, tr_apply, h]
  · exact Or.inl fun p ↦ by simp only [Equiv.Perm.mul_apply, tr_apply, h]

lemma prod_map_conj (l : List (Equiv.Perm (ℕ × ℕ))) :
    (l.map fun τ ↦ tr * τ * tr).prod = tr * l.prod * tr := by
  induction l with
  | nil => simp [tr_mul_tr]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    calc tr * a * tr * (tr * l.prod * tr) = tr * a * (tr * tr) * l.prod * tr := by
          simp only [mul_assoc]
      _ = tr * (a * l.prod) * tr := by rw [tr_mul_tr, mul_one]; simp only [mul_assoc]

lemma four_of_conj {σ : Equiv.Perm (ℕ × ℕ)}
    (h : ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length ≤ 4 ∧ (∀ τ ∈ l, IsAxial τ) ∧
      l.prod = tr * σ * tr) :
    ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length ≤ 4 ∧ (∀ τ ∈ l, IsAxial τ) ∧ l.prod = σ := by
  obtain ⟨l, hl, hax, hp⟩ := h
  refine ⟨l.map fun τ ↦ tr * τ * tr, by simpa using hl, fun τ hτ ↦ ?_, ?_⟩
  · obtain ⟨τ', h', rfl⟩ := List.mem_map.1 hτ
    exact isAxial_conj (hax τ' h')
  · rw [prod_map_conj, hp]
    calc tr * (tr * σ * tr) * tr = (tr * tr) * σ * (tr * tr) := by simp only [mul_assoc]
      _ = σ := by rw [tr_mul_tr, one_mul, mul_one]

/-- Either the rows `≥ m` are reached from infinitely many columns for every `m`, or the same holds
after transposing: otherwise an infinite quadrant would map injectively into a finite set. -/
lemma cols_or_rows (σ : Equiv.Perm (ℕ × ℕ)) :
    (∀ m, {j : ℕ | ∃ y : ℕ × ℕ, y.2 = j ∧ m ≤ (σ y).1}.Infinite) ∨
      (∀ m, {j : ℕ | ∃ y : ℕ × ℕ, y.2 = j ∧ m ≤ ((tr * σ * tr) y).1}.Infinite) := by
  by_contra h
  push Not at h
  obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := h
  obtain ⟨M, hM⟩ := hm.bddAbove
  obtain ⟨M', hM'⟩ := hm'.bddAbove
  have key : ∀ k : ℕ, (σ (M' + 1 + k, M + 1 + k)).1 < m ∧ (σ (M' + 1 + k, M + 1 + k)).2 < m' := by
    intro k
    constructor
    · by_contra hc
      push Not at hc
      have := hM ⟨(M' + 1 + k, M + 1 + k), rfl, hc⟩
      omega
    · by_contra hc
      push Not at hc
      have := hM' ⟨(M + 1 + k, M' + 1 + k), rfl, by
        simpa only [Equiv.Perm.mul_apply, tr_apply] using hc⟩
      omega
  let f : ℕ → Fin m × Fin m' := fun k ↦ (⟨_, (key k).1⟩, ⟨_, (key k).2⟩)
  have hf : Function.Injective f := fun k k' hkk ↦ by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hkk
    have := σ.injective (Prod.ext hkk.1 hkk.2)
    simp only [Prod.mk.injEq] at this
    omega
  exact not_injective_infinite_finite f hf

end Transpose

section Three

/-- Row-preserving permutations. -/
def IsRowP (τ : Equiv.Perm (ℕ × ℕ)) : Prop := ∀ p, (τ p).1 = p.1

/-- Column-preserving permutations. -/
def IsColP (τ : Equiv.Perm (ℕ × ℕ)) : Prop := ∀ p, (τ p).2 = p.2

lemma rowP_one : IsRowP 1 := fun _ ↦ rfl

lemma colP_one : IsColP 1 := fun _ ↦ rfl

lemma rowP_mul {a b : Equiv.Perm (ℕ × ℕ)} (ha : IsRowP a) (hb : IsRowP b) : IsRowP (a * b) :=
  fun p ↦ by rw [Equiv.Perm.mul_apply, ha, hb]

lemma colP_mul {a b : Equiv.Perm (ℕ × ℕ)} (ha : IsColP a) (hb : IsColP b) : IsColP (a * b) :=
  fun p ↦ by rw [Equiv.Perm.mul_apply, ha, hb]

/-- A product of at most three axial permutations has the form row-column-row or
column-row-column. -/
lemma three_form {l : List (Equiv.Perm (ℕ × ℕ))} (hl : l.length ≤ 3)
    (hax : ∀ τ ∈ l, IsAxial τ) : ∃ a b c, ((IsRowP a ∧ IsColP b ∧ IsRowP c) ∨
      (IsColP a ∧ IsRowP b ∧ IsColP c)) ∧ l.prod = a * b * c := by
  match l, hl, hax with
  | [], _, _ => exact ⟨1, 1, 1, Or.inl ⟨rowP_one, colP_one, rowP_one⟩, by simp⟩
  | [x], _, hax =>
    rcases hax x (by simp) with hx | hx
    · exact ⟨x, 1, 1, Or.inl ⟨hx, colP_one, rowP_one⟩, by simp⟩
    · exact ⟨x, 1, 1, Or.inr ⟨hx, rowP_one, colP_one⟩, by simp⟩
  | [x, y], _, hax =>
    rcases hax x (by simp) with hx | hx <;> rcases hax y (by simp) with hy | hy
    · exact ⟨x * y, 1, 1, Or.inl ⟨rowP_mul hx hy, colP_one, rowP_one⟩, by simp⟩
    · exact ⟨x, y, 1, Or.inl ⟨hx, hy, rowP_one⟩, by simp⟩
    · exact ⟨x, y, 1, Or.inr ⟨hx, hy, colP_one⟩, by simp⟩
    · exact ⟨x * y, 1, 1, Or.inr ⟨colP_mul hx hy, rowP_one, colP_one⟩, by simp⟩
  | [x, y, z], _, hax =>
    rcases hax x (by simp) with hx | hx <;> rcases hax y (by simp) with hy | hy <;>
      rcases hax z (by simp) with hz | hz
    · exact ⟨x * y * z, 1, 1, Or.inl ⟨rowP_mul (rowP_mul hx hy) hz, colP_one, rowP_one⟩,
        by simp [mul_assoc]⟩
    · exact ⟨x * y, z, 1, Or.inl ⟨rowP_mul hx hy, hz, rowP_one⟩, by simp [mul_assoc]⟩
    · exact ⟨x, y, z, Or.inl ⟨hx, hy, hz⟩, by simp [mul_assoc]⟩
    · exact ⟨x, y * z, 1, Or.inl ⟨hx, colP_mul hy hz, rowP_one⟩, by simp⟩
    · exact ⟨x, y * z, 1, Or.inr ⟨hx, rowP_mul hy hz, colP_one⟩, by simp⟩
    · exact ⟨x, y, z, Or.inr ⟨hx, hy, hz⟩, by simp [mul_assoc]⟩
    · exact ⟨x * y, z, 1, Or.inr ⟨colP_mul hx hy, hz, colP_one⟩, by simp [mul_assoc]⟩
    · exact ⟨x * y * z, 1, 1, Or.inr ⟨colP_mul (colP_mul hx hy) hz, rowP_one, colP_one⟩,
        by simp [mul_assoc]⟩
  | _ :: _ :: _ :: _ :: _, hl, _ => simp only [List.length_cons] at hl; omega

/-- If all points sent to row `0` come from row `1`, and some point of row `1` is not sent to row
`0`, then `σ` is not row-column-row. -/
lemma not_rcr {σ : Equiv.Perm (ℕ × ℕ)} (h0 : ∀ y, (σ y).1 = 0 → y.1 = 1) {q : ℕ × ℕ}
    (hq1 : q.1 = 1) (hq : (σ q).1 ≠ 0) {a b c : Equiv.Perm (ℕ × ℕ)} (ha : IsRowP a)
    (hb : IsColP b) (hc : IsRowP c) : a * b * c ≠ σ := by
  intro hσ
  set j := (c q).2
  have hcq : (c q).1 = 1 := by rw [hc, hq1]
  set z := b⁻¹ (0, j)
  have hbz : b z = (0, j) := by simp [z]
  have hz2 : z.2 = j := by rw [← hb z, hbz]
  set w := c⁻¹ z
  have hcw : c w = z := by simp [w]
  have hw : (σ w).1 = 0 := by
    rw [← hσ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcw, hbz, ha]
  have hz1 : z.1 = 1 := by rw [← hcw, hc, h0 w hw]
  have hzq : z = c q := Prod.ext (hz1.trans hcq.symm) hz2
  apply hq
  rw [← hσ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hzq, hbz, ha]

/-- The column version of `not_rcr`. -/
lemma not_crc {σ : Equiv.Perm (ℕ × ℕ)} (h0 : ∀ y, (σ y).2 = 0 → y.2 = 1) {q : ℕ × ℕ}
    (hq1 : q.2 = 1) (hq : (σ q).2 ≠ 0) {a b c : Equiv.Perm (ℕ × ℕ)} (ha : IsColP a)
    (hb : IsRowP b) (hc : IsColP c) : a * b * c ≠ σ := by
  intro hσ
  set j := (c q).1
  have hcq : (c q).2 = 1 := by rw [hc, hq1]
  set z := b⁻¹ (j, 0)
  have hbz : b z = (j, 0) := by simp [z]
  have hz1 : z.1 = j := by rw [← hb z, hbz]
  set w := c⁻¹ z
  have hcw : c w = z := by simp [w]
  have hw : (σ w).2 = 0 := by
    rw [← hσ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcw, hbz, ha]
  have hz2 : z.2 = 1 := by rw [← hcw, hc, h0 w hw]
  have hzq : z = c q := Prod.ext hz1 (hz2.trans hcq.symm)
  apply hq
  rw [← hσ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hzq, hbz, ha]

/-- The involution exchanging `(0, j)` with `(1, 2j)` and `(i, 0)` with `(2i, 1)` (`i, j ≥ 1`),
and `(0, 0)` with `(1, 1)`. -/
def f0 (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = 0 ∧ x.2 = 0 then (1, 1)
  else if x.1 = 1 ∧ x.2 = 1 then (0, 0)
  else if x.1 = 0 then (1, 2 * x.2)
  else if x.1 = 1 ∧ x.2 % 2 = 0 ∧ x.2 ≠ 0 then (0, x.2 / 2)
  else if x.2 = 0 then (2 * x.1, 1)
  else if x.2 = 1 ∧ x.1 % 2 = 0 ∧ x.1 ≠ 0 then (x.1 / 2, 0)
  else x

/-- The graph of `f0`, in linear arithmetic. -/
def Q (i j a b : ℕ) : Prop :=
  (i = 0 ∧ j = 0 ∧ a = 1 ∧ b = 1) ∨ (i = 1 ∧ j = 1 ∧ a = 0 ∧ b = 0) ∨
    (i = 0 ∧ j ≠ 0 ∧ a = 1 ∧ b = 2 * j) ∨ (i = 1 ∧ j % 2 = 0 ∧ j ≠ 0 ∧ a = 0 ∧ b = j / 2) ∨
      (i ≠ 0 ∧ j = 0 ∧ a = 2 * i ∧ b = 1) ∨ (j = 1 ∧ i % 2 = 0 ∧ i ≠ 0 ∧ a = i / 2 ∧ b = 0) ∨
        (i ≠ 0 ∧ j ≠ 0 ∧ ¬ (i = 1 ∧ j = 1) ∧ ¬ (i = 1 ∧ j % 2 = 0) ∧
          ¬ (j = 1 ∧ i % 2 = 0) ∧ a = i ∧ b = j)

lemma f0_spec (i j : ℕ) : Q i j (f0 (i, j)).1 (f0 (i, j)).2 := by
  unfold Q
  by_cases c1 : i = 0 ∧ j = 0
  · have e : f0 (i, j) = (1, 1) := by dsimp only [f0]; rw [if_pos c1]
    rw [e]
    exact Or.inl ⟨c1.1, c1.2, rfl, rfl⟩
  by_cases c2 : i = 1 ∧ j = 1
  · have e : f0 (i, j) = (0, 0) := by dsimp only [f0]; rw [if_neg c1, if_pos c2]
    rw [e]
    exact Or.inr (Or.inl ⟨c2.1, c2.2, rfl, rfl⟩)
  by_cases c3 : i = 0
  · have e : f0 (i, j) = (1, 2 * j) := by dsimp only [f0]; rw [if_neg c1, if_neg c2, if_pos c3]
    rw [e]
    exact Or.inr (Or.inr (Or.inl ⟨c3, by omega, rfl, rfl⟩))
  by_cases c4 : i = 1 ∧ j % 2 = 0 ∧ j ≠ 0
  · have e : f0 (i, j) = (0, j / 2) := by
      dsimp only [f0]; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    rw [e]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c4.1, c4.2.1, c4.2.2, rfl, rfl⟩)))
  by_cases c5 : j = 0
  · have e : f0 (i, j) = (2 * i, 1) := by
      dsimp only [f0]; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]
    rw [e]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c3, c5, rfl, rfl⟩))))
  by_cases c6 : j = 1 ∧ i % 2 = 0 ∧ i ≠ 0
  · have e : f0 (i, j) = (i / 2, 0) := by
      dsimp only [f0]; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6]
    rw [e]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c6.1, c6.2.1, c6.2.2, rfl, rfl⟩)))))
  have e : f0 (i, j) = (i, j) := by
    dsimp only [f0]; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6]
  rw [e]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c3, c5, c2, by omega, by omega, rfl,
    rfl⟩)))))

lemma f0_involutive : Function.Involutive f0 := by
  rintro ⟨i, j⟩
  have h1 := f0_spec i j
  rcases hy : f0 (i, j) with ⟨a, b⟩
  rw [hy] at h1
  have h2 := f0_spec a b
  rcases hz : f0 (a, b) with ⟨c, d⟩
  rw [hz] at h2
  dsimp only [Q] at h1 h2
  simp only [Prod.mk.injEq]
  omega

/-- A permutation that is not a product of three axial permutations. -/
def σ0 : Equiv.Perm (ℕ × ℕ) := f0_involutive.toPerm

lemma σ0_spec (i j : ℕ) : Q i j (σ0 (i, j)).1 (σ0 (i, j)).2 := f0_spec i j

lemma σ0_row (y : ℕ × ℕ) (h : (σ0 y).1 = 0) : y.1 = 1 := by
  obtain ⟨i, j⟩ := y
  have := σ0_spec i j
  dsimp only [Q] at this ⊢
  omega

lemma σ0_col (y : ℕ × ℕ) (h : (σ0 y).2 = 0) : y.2 = 1 := by
  obtain ⟨i, j⟩ := y
  have := σ0_spec i j
  dsimp only [Q] at this ⊢
  omega

lemma σ0_one_zero : (σ0 (1, 0)).1 ≠ 0 := by
  have := σ0_spec 1 0
  dsimp only [Q] at this
  omega

lemma σ0_zero_one : (σ0 (0, 1)).2 ≠ 0 := by
  have := σ0_spec 0 1
  dsimp only [Q] at this
  omega

lemma not_three : ¬ ∀ σ : Equiv.Perm (ℕ × ℕ), ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length ≤ 3 ∧
    (∀ τ ∈ l, IsAxial τ) ∧ l.prod = σ := by
  intro h
  obtain ⟨l, hl, hax, hp⟩ := h σ0
  obtain ⟨a, b, c, hform, hprod⟩ := three_form hl hax
  rw [hprod] at hp
  rcases hform with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact not_rcr σ0_row (q := (1, 0)) rfl σ0_one_zero ha hb hc hp
  · exact not_crc σ0_col (q := (0, 1)) rfl σ0_zero_one ha hb hc hp

end Three

/-- **Variant `four`** (Ehrenfeucht and Grzegorek): four axial permutations always suffice, three
do not. -/
theorem scottish_book_47.variants.four :
    type_of% ScottishBook47.scottish_book_47.variants.four := by
  refine ⟨fun σ ↦ ?_, not_three⟩
  rcases cols_or_rows σ with hC | hR
  · exact four_axial_of_cols σ hC
  · exact four_of_conj (four_axial_of_cols _ hR)

end Funktor.ScottishBook47Four

