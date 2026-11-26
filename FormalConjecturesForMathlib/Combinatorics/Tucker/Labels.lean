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

public import FormalConjecturesForMathlib.Combinatorics.Tucker.Kuhn

/-!
# Labels, sign sets and orthant boxes for Tucker's lemma

Points of the grid `{-m, …, m}ⁿ` carry labels in `Fin n × Bool` (`(i, true)` stands for `+i`,
`(i, false)` for `-i`), antipodal on the boundary. Tucker's lemma: some Kuhn simplex contains two
points with complementary labels `(i, b)`, `(i, !b)`.

The proof counts degrees in the graph of *happy* simplices (those whose labels contain the sign set
of the orthant face they span): the origin has degree one and, without complementary labels, every
other happy simplex has degree two, which contradicts the handshake lemma.

This file: sign sets, the grid, orthant boxes and their relation to the pseudomanifold lemma.
The facet criterion `facet_iff_outer` rests on `mem_image_fst_sgnSet` (a coordinate occurs in the
sign set iff some point is nonzero there) and `mem_sgnSet_of_forall_eq` (a common nonzero value
contributes its sign).
It also contains two counting lemmas about labellings: `Finset.card_filter_notMem_eq_one` and
`Finset.card_filter_exists_ne_eq_eq_two`, the latter via `Finset.image_erase_eq_image_of_map_eq`
(erasing a point with a twin does not change the image) and
`Finset.injOn_erase_of_card_image_add_one_eq` (erasing one of the twins leaves an injective map).

## References

* A. W. Tucker, *Some topological properties of disk and sphere*, Proc. First Canadian Math.
  Congress, Montreal 1945, 285–309 (1946).
* R. M. Freund, M. J. Todd, *A constructive proof of Tucker's combinatorial lemma*,
  J. Combin. Theory Ser. A 30 (1981), 321–325.
* J. Matoušek, *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003.
-/

@[expose] public section

namespace Tucker

open Finset

variable {n : ℕ}

/-- The complementary label. -/
def flipL (l : Fin n × Bool) : Fin n × Bool := (l.1, !l.2)

/-- The signed coordinates of a point: `(i, true)` if `xᵢ > 0`, `(i, false)` if `xᵢ < 0`. -/
def signs (x : Fin n → ℤ) : Finset (Fin n × Bool) :=
  (univ.filter fun i ↦ x i ≠ 0).image fun i ↦ (i, decide (0 < x i))

/-- The sign set of a set of points. -/
def sgnSet (σ : Finset (Fin n → ℤ)) : Finset (Fin n × Bool) := σ.biUnion signs

/-- A sign set without complementary pair. -/
def Consistent (T : Finset (Fin n × Bool)) : Prop := ∀ i, ¬ ((i, true) ∈ T ∧ (i, false) ∈ T)

/-- The grid `{-m, …, m}ⁿ`. -/
noncomputable def grid (m : ℕ) : Finset (Fin n → ℤ) :=
  box univ (fun _ ↦ -(m : ℤ)) (fun _ ↦ (m : ℤ)) 0

/-- The closed orthant face of the grid with sign set `T`. -/
noncomputable def orthBox (m : ℕ) (T : Finset (Fin n × Bool)) : Finset (Fin n → ℤ) :=
  box (T.image Prod.fst) (fun i ↦ if (i, true) ∈ T then 0 else -(m : ℤ))
    (fun i ↦ if (i, true) ∈ T then (m : ℤ) else 0) 0

lemma mem_signs {x : Fin n → ℤ} {i : Fin n} {b : Bool} :
    (i, b) ∈ signs x ↔ x i ≠ 0 ∧ b = decide (0 < x i) := by
  simp only [signs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨hj, rfl⟩
  · rintro ⟨hi, hb⟩
    exact ⟨i, hi, rfl, hb.symm⟩

lemma mem_grid {m : ℕ} {x : Fin n → ℤ} : x ∈ grid m ↔ ∀ i, -(m : ℤ) ≤ x i ∧ x i ≤ m := by
  simp [grid, mem_box]

lemma mem_sgnSet {σ : Finset (Fin n → ℤ)} {i : Fin n} {b : Bool} :
    (i, b) ∈ sgnSet σ ↔ ∃ x ∈ σ, x i ≠ 0 ∧ b = decide (0 < x i) := by
  simp only [sgnSet, Finset.mem_biUnion, mem_signs]

lemma signs_subset_sgnSet {σ : Finset (Fin n → ℤ)} {x : Fin n → ℤ} (hx : x ∈ σ) :
    signs x ⊆ sgnSet σ :=
  Finset.subset_biUnion_of_mem signs hx

/-- The signs of `x` lie in `T` iff every nonzero coordinate contributes its sign to `T`. -/
lemma signs_subset_iff {x : Fin n → ℤ} {T : Finset (Fin n × Bool)} :
    signs x ⊆ T ↔ ∀ i, x i ≠ 0 → (i, decide (0 < x i)) ∈ T := by
  refine ⟨fun h i hi ↦ h (mem_signs.2 ⟨hi, rfl⟩), fun h ⟨i, b⟩ hl ↦ ?_⟩
  obtain ⟨hne, rfl⟩ := mem_signs.1 hl
  exact h i hne

/-- One coordinate of `mem_orthBox`: for `-m ≤ y ≤ m`, the bounds of the orthant box of a
consistent `T` in coordinate `i` hold iff `y = 0` or the sign of `y` at `i` lies in `T`. -/
lemma orthBox_coord_iff {m : ℕ} {T : Finset (Fin n × Bool)} (hT : Consistent T) {i : Fin n}
    {y : ℤ} (hy : -(m : ℤ) ≤ y ∧ y ≤ m) :
    (((∃ c, (i, c) ∈ T) → (if (i, true) ∈ T then 0 else -(m : ℤ)) ≤ y ∧
        y ≤ if (i, true) ∈ T then (m : ℤ) else 0) ∧ ((¬ ∃ c, (i, c) ∈ T) → y = 0)) ↔
      (y ≠ 0 → (i, decide (0 < y)) ∈ T) := by
  have hTi := hT i
  rw [show (∃ c, (i, c) ∈ T) ↔ (i, false) ∈ T ∨ (i, true) ∈ T from Bool.exists_bool]
  by_cases ht : (i, true) ∈ T <;> by_cases hf : (i, false) ∈ T <;> by_cases hy0 : 0 < y <;>
    simp only [hy0, decide_true, decide_false] <;> simp_all <;> omega

/-- Membership in an orthant box: the signs of the point lie in the sign set. -/
lemma mem_orthBox {m : ℕ} {T : Finset (Fin n × Bool)} (hT : Consistent T) {x : Fin n → ℤ}
    (hx : x ∈ grid m) : x ∈ orthBox m T ↔ signs x ⊆ T := by
  rw [mem_grid] at hx
  simp only [orthBox, mem_box, Finset.mem_image, Prod.exists, exists_and_right,
    exists_eq_right, Pi.zero_apply]
  rw [signs_subset_iff, ← forall_and]
  exact forall_congr' fun i ↦ orthBox_coord_iff hT (hx i)

/-- A set of grid points lies in the orthant box of `T` iff its sign set is contained in `T`. -/
lemma subset_orthBox_iff {m : ℕ} {T : Finset (Fin n × Bool)} (hT : Consistent T)
    {σ : Finset (Fin n → ℤ)} (hσ : σ ⊆ grid m) : σ ⊆ orthBox m T ↔ sgnSet σ ⊆ T := by
  constructor
  · intro h l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.1 hl
    exact ((mem_orthBox hT (hσ hx)).1 (h hx)) hl
  · intro h x hx
    exact (mem_orthBox hT (hσ hx)).2 ((signs_subset_sgnSet hx).trans h)

/-- The sign set of a Kuhn simplex is consistent. -/
lemma IsKSimplex.consistent {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ) :
    Consistent (sgnSet σ) := by
  rintro i ⟨h1, h2⟩
  rw [mem_sgnSet] at h1 h2
  obtain ⟨x, hx, hx0, hxs⟩ := h1
  obtain ⟨y, hy, hy0, hys⟩ := h2
  have hxp : 0 < x i := by
    by_contra hc
    simp [hc] at hxs
  have hyn : ¬ 0 < y i := by
    intro hc
    simp [hc] at hys
  have := h.spread x hx y hy i
  omega

lemma card_image_fst {T : Finset (Fin n × Bool)} (hT : Consistent T) :
    (T.image Prod.fst).card = T.card := by
  refine Finset.card_image_of_injOn fun l hl l' hl' hll' ↦ ?_
  obtain ⟨i, b⟩ := l
  obtain ⟨i', b'⟩ := l'
  simp only at hll'
  subst hll'
  have hl1 : (i, b) ∈ T := hl
  have hl2 : (i, b') ∈ T := hl'
  cases b <;> cases b'
  · rfl
  · exact absurd ⟨hl2, hl1⟩ (hT i)
  · exact absurd ⟨hl1, hl2⟩ (hT i)
  · rfl

lemma orthBox_subset_grid {m : ℕ} {T : Finset (Fin n × Bool)} : orthBox m T ⊆ grid m := by
  intro x hx
  simp only [orthBox, mem_box, Finset.mem_image, Prod.exists, exists_and_right,
    exists_eq_right, Pi.zero_apply] at hx
  rw [mem_grid]
  intro i
  by_cases hi : ∃ c, (i, c) ∈ T
  · have := hx.1 i hi
    split_ifs at this <;> omega
  · rw [hx.2 i hi]
    omega

/-- A Kuhn simplex in the grid has at most one more point than its sign set has elements. -/
lemma IsKSimplex.card_le_sgnSet {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ) :
    σ.card ≤ (sgnSet σ).card + 1 := by
  have h1 := h.card_le
  have h2 : (univ.filter fun i ↦ h.lo i < h.hi i) ⊆ (sgnSet σ).image Prod.fst := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]
    by_cases h0 : h.lo i = 0
    · refine ⟨decide (0 < h.hi i), mem_sgnSet.2 ⟨h.hi, h.hi_mem, by omega, rfl⟩⟩
    · exact ⟨decide (0 < h.lo i), mem_sgnSet.2 ⟨h.lo, h.lo_mem, h0, rfl⟩⟩
  have h3 := Finset.card_le_card h2
  rw [card_image_fst h.consistent] at h3
  omega

/-- A Kuhn simplex inside the orthant box of a consistent `T` has at most `#T + 1` points. -/
lemma IsKSimplex.card_le_of_sgnSet_subset {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ)
    {T : Finset (Fin n × Bool)} (hT : sgnSet σ ⊆ T) : σ.card ≤ T.card + 1 :=
  h.card_le_sgnSet.trans (by have := Finset.card_le_card hT; omega)

open Classical in
/-- Extensions of a Kuhn simplex `σ` in the grid by one point keeping the sign set inside a
consistent `T` with `#T = #σ`: two of them, or one if `σ` lies in a facet of the orthant box. -/
lemma card_ext {m : ℕ} (hm : 1 ≤ m) {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ)
    (hσ : σ ⊆ grid m) {T : Finset (Fin n × Bool)} (hT : Consistent T) (hST : sgnSet σ ⊆ T)
    (hk : σ.card = T.card) :
    ((grid m).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ) ∧ sgnSet (insert p σ) ⊆ T).card =
      if ∃ i ∈ T.image Prod.fst,
        (∀ x ∈ σ, x i = if (i, true) ∈ T then 0 else -(m : ℤ)) ∨
        (∀ x ∈ σ, x i = if (i, true) ∈ T then (m : ℤ) else 0) then 1 else 2 := by
  have hsub : σ ⊆ orthBox m T := (subset_orthBox_iff hT hσ).2 hST
  have heq : ((grid m).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ) ∧
      sgnSet (insert p σ) ⊆ T) =
      (orthBox m T).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpg, hpσ, hps, hpT⟩
      refine ⟨?_, hpσ, hps⟩
      have := (subset_orthBox_iff hT (Finset.insert_subset hpg hσ)).2 hpT
      exact this (Finset.mem_insert_self p σ)
    · rintro ⟨hpB, hpσ, hps⟩
      refine ⟨orthBox_subset_grid hpB, hpσ, hps, ?_⟩
      exact (subset_orthBox_iff hT (Finset.insert_subset (orthBox_subset_grid hpB) hσ)).1
        (Finset.insert_subset hpB hsub)
  rw [heq]
  refine h.card_cofacets (fun i _ ↦ ?_) hsub (by rw [hk, card_image_fst hT])
  split_ifs <;> omega

/-- A coordinate `i` occurs in the sign set of `σ` iff some point of `σ` is nonzero at `i`. -/
lemma mem_image_fst_sgnSet {σ : Finset (Fin n → ℤ)} {i : Fin n} :
    i ∈ (sgnSet σ).image Prod.fst ↔ ∃ x ∈ σ, x i ≠ 0 := by
  simp only [Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_sgnSet]
  exact ⟨fun ⟨_, x, hx, hx0, _⟩ ↦ ⟨x, hx, hx0⟩, fun ⟨x, hx, hx0⟩ ↦ ⟨_, x, hx, hx0, rfl⟩⟩

/-- If all points of a nonempty `σ` take the same nonzero value `c` at `i`, the sign of `c` at `i`
lies in the sign set of `σ`. -/
lemma mem_sgnSet_of_forall_eq {σ : Finset (Fin n → ℤ)} (hne : σ.Nonempty) {i : Fin n} {c : ℤ}
    (hc : c ≠ 0) (h : ∀ x ∈ σ, x i = c) : (i, decide (0 < c)) ∈ sgnSet σ := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact mem_sgnSet.2 ⟨x₀, hx₀, by rw [h x₀ hx₀]; exact hc, by rw [h x₀ hx₀]⟩

/-- When `σ` spans its sign set, the facet condition of its orthant box means lying on the outer
boundary of the grid. -/
lemma facet_iff_outer {m : ℕ} (hm : 1 ≤ m) {σ : Finset (Fin n → ℤ)} (hne : σ.Nonempty)
    (hT : Consistent (sgnSet σ)) :
    (∃ i ∈ (sgnSet σ).image Prod.fst,
        (∀ x ∈ σ, x i = if (i, true) ∈ sgnSet σ then 0 else -(m : ℤ)) ∨
        (∀ x ∈ σ, x i = if (i, true) ∈ sgnSet σ then (m : ℤ) else 0)) ↔
      ∃ i, (∀ x ∈ σ, x i = m) ∨ (∀ x ∈ σ, x i = -(m : ℤ)) := by
  constructor
  · rintro ⟨i, hi, hcst | hcst⟩ <;> by_cases ht : (i, true) ∈ sgnSet σ
    · obtain ⟨y, hy, hy0⟩ := mem_image_fst_sgnSet.1 (Finset.mem_image_of_mem Prod.fst ht)
      exact (hy0 (by simpa [ht] using hcst y hy)).elim
    · exact ⟨i, Or.inr fun x hx ↦ by simpa [ht] using hcst x hx⟩
    · exact ⟨i, Or.inl fun x hx ↦ by simpa [ht] using hcst x hx⟩
    · obtain ⟨y, hy, hy0⟩ := mem_image_fst_sgnSet.1 hi
      exact (hy0 (by simpa [ht] using hcst y hy)).elim
  · rintro ⟨i, hcst | hcst⟩
    · have ht : (i, true) ∈ sgnSet σ := by
        simpa [show 0 < m by omega] using mem_sgnSet_of_forall_eq hne (by omega) hcst
      exact ⟨i, Finset.mem_image_of_mem Prod.fst ht, Or.inr fun x hx ↦ by rw [if_pos ht, hcst x hx]⟩
    · have hf : (i, false) ∈ sgnSet σ := by
        simpa [show ¬ (m : ℤ) < 0 by omega] using mem_sgnSet_of_forall_eq hne (by omega) hcst
      have ht : (i, true) ∉ sgnSet σ := fun ht ↦ hT i ⟨ht, hf⟩
      exact ⟨i, Finset.mem_image_of_mem Prod.fst hf, Or.inl fun x hx ↦ by rw [if_neg ht, hcst x hx]⟩

/-- When the sign set is `sgnSet σ ∪ {ℓ}`, the simplex lies in the inner facet `x_{ℓ.1} = 0`. -/
lemma facet_of_insert {m : ℕ} {σ : Finset (Fin n → ℤ)} {T : Finset (Fin n × Bool)}
    {l : Fin n × Bool} (hl : l ∈ T) (hT : Consistent T)
    (hnot : ∀ c, (l.1, c) ∉ sgnSet σ) :
    ∃ i ∈ T.image Prod.fst,
        (∀ x ∈ σ, x i = if (i, true) ∈ T then 0 else -(m : ℤ)) ∨
        (∀ x ∈ σ, x i = if (i, true) ∈ T then (m : ℤ) else 0) := by
  obtain ⟨i, b⟩ := l
  have hzero : ∀ x ∈ σ, x i = 0 := fun x hx ↦ by
    by_contra h0
    exact hnot (decide (0 < x i)) (mem_sgnSet.2 ⟨x, hx, h0, rfl⟩)
  refine ⟨i, Finset.mem_image.2 ⟨_, hl, rfl⟩, ?_⟩
  cases b
  · right
    have ht : (i, true) ∉ T := fun ht ↦ hT i ⟨ht, hl⟩
    intro x hx
    rw [if_neg ht, hzero x hx]
  · left
    intro x hx
    rw [if_pos hl, hzero x hx]

/-- (Injective labels.) If `f` is injective on `s` and the image exceeds `A ⊆ f(s)` by one
element, exactly one point of `s` has its value outside `A`. -/
lemma _root_.Finset.card_filter_notMem_eq_one {α β : Type*} [DecidableEq β] {f : α → β}
    {s : Finset α} (hinj : Set.InjOn f s) {A : Finset β} (hA : A ⊆ s.image f)
    (hcard : (s.image f).card = A.card + 1) : (s.filter fun v ↦ f v ∉ A).card = 1 := by
  have hd : (s.image f \ A).card = 1 := by rw [Finset.card_sdiff_of_subset hA]; omega
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 hd
  have hlmem : l ∈ s.image f \ A := by rw [hl]; exact Finset.mem_singleton_self l
  obtain ⟨v, hv, hvl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hlmem).1
  rw [Finset.card_eq_one]
  refine ⟨v, Finset.ext fun w ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hwA⟩
    have : f w ∈ s.image f \ A := Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem f hw, hwA⟩
    rw [hl, Finset.mem_singleton, ← hvl] at this
    exact hinj hw hv this
  · rintro rfl
    exact ⟨hv, by rw [hvl]; exact (Finset.mem_sdiff.1 hlmem).2⟩

/- ### Erasing one of two twins -/

/-- Erasing a point `u` that shares its value with another point `w ∈ s` does not change the
image of `s`. -/
lemma _root_.Finset.image_erase_eq_image_of_map_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {s : Finset α} {u w : α} (hw : w ∈ s) (hwu : w ≠ u) (hf : f w = f u) :
    (s.erase u).image f = s.image f := by
  refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
    fun b hb ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
  by_cases hxu : x = u
  · subst hxu
    exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwu, hw⟩, hf⟩
  · exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hxu, hx⟩, rfl⟩

/-- If the image of `s` has one element fewer than `s` and `u ∈ s` shares its value with another
point `w ∈ s`, then `f` is injective on `s.erase u`. -/
lemma _root_.Finset.injOn_erase_of_card_image_add_one_eq {α β : Type*} [DecidableEq α]
    [DecidableEq β] {f : α → β} {s : Finset α} (hcard : (s.image f).card + 1 = s.card) {u w : α}
    (hu : u ∈ s) (hw : w ∈ s) (hwu : w ≠ u) (hf : f w = f u) : Set.InjOn f (s.erase u) := by
  refine Finset.injOn_of_card_image_eq ?_
  rw [Finset.image_erase_eq_image_of_map_eq hw hwu hf, Finset.card_erase_of_mem hu]
  omega

/-- (One pair of twins.) If the image of `s` has one element fewer than `s`, exactly two points of
`s` share their value with another point. -/
lemma _root_.Finset.card_filter_exists_ne_eq_eq_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {s : Finset α} (hcard : (s.image f).card + 1 = s.card) :
    (s.filter fun v ↦ ∃ w ∈ s, w ≠ v ∧ f w = f v).card = 2 := by
  obtain ⟨v, hv, w, hw, hne, hvw⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := s.image f) (by omega) fun x hx ↦ Finset.mem_image_of_mem f hx
  have hiv := Finset.injOn_erase_of_card_image_add_one_eq hcard hv hw hne.symm hvw.symm
  have hiw := Finset.injOn_erase_of_card_image_add_one_eq hcard hw hv hne hvw
  rw [Finset.card_eq_two]
  refine ⟨v, w, hne, Finset.ext fun u ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, u', hu', hne', hf⟩
    by_contra hc
    push Not at hc
    by_cases hu'v : u' = v
    · rw [hu'v] at hf
      exact hc.1 (hiw (Finset.mem_erase.2 ⟨hc.2, hu⟩) (Finset.mem_erase.2 ⟨hne, hv⟩) hf.symm)
    · exact hne' (hiv (Finset.mem_erase.2 ⟨hu'v, hu'⟩) (Finset.mem_erase.2 ⟨hc.1, hu⟩) hf)
  · rintro (rfl | rfl)
    · exact ⟨hv, w, hw, fun h ↦ hne h.symm, hvw.symm⟩
    · exact ⟨hw, v, hv, hne, hvw⟩

end Tucker
