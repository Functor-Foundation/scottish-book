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

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Order.CompletePartialOrder

/-!
# The binary tree of boxes

Boxes are pairs of corners `(lo, hi)`; the box of a word `s : List Bool` is obtained from the unit
cube by cutting, at level `k`, the `(k mod n)`-th coordinate at the level `cut s` and keeping the
lower (`false`) or the upper (`true`) part. Words grow at the head, so `t` refines `s` when `s` is
a suffix of `t`. With cuts in the middle third, the boxes of level `k` are nonempty, cover the
cube, have pairwise disjoint interiors, and their sides are at most `(2/3) ^ (k / n)`.
-/

@[expose] public section

open Set Function

namespace OxtobyUlam

variable {n : ℕ}

/-- The coordinate cut at level `k`. -/
def coordAt [NeZero n] (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- A box given by its corners. -/
abbrev BoxC (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

namespace BoxC

/-- The closed box. -/
def set (B : BoxC n) : Set (Fin n → ℝ) := Icc B.1 B.2

/-- The open box. -/
def ioo (B : BoxC n) : Set (Fin n → ℝ) := Set.pi univ fun j ↦ Ioo (B.1 j) (B.2 j)

/-- The boundary of the box. -/
def bdry (B : BoxC n) : Set (Fin n → ℝ) := B.set \ B.ioo

theorem ioo_subset_set (B : BoxC n) : B.ioo ⊆ B.set := fun _ hx ↦
  ⟨fun j ↦ (hx j (mem_univ j)).1.le, fun j ↦ (hx j (mem_univ j)).2.le⟩

theorem isOpen_ioo (B : BoxC n) : IsOpen B.ioo :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

theorem isClosed_set (B : BoxC n) : IsClosed B.set := isClosed_Icc

theorem closure_ioo (B : BoxC n) (h : ∀ j, B.1 j < B.2 j) : closure B.ioo = B.set := by
  rw [ioo, closure_pi_set, set, ← pi_univ_Icc]
  congr 1
  ext j : 1
  exact closure_Ioo (h j).ne

/-- If the open boxes are disjoint, the closed box does not meet the other open box. -/
theorem disjoint_set_ioo {B B' : BoxC n} (h : ∀ j, B.1 j < B.2 j) (hd : Disjoint B.ioo B'.ioo) :
    Disjoint B.set B'.ioo := by
  rw [← closure_ioo B h]
  exact hd.closure_left B'.isOpen_ioo

end BoxC

/-- The lower (`false`) or upper (`true`) part of `B` cut at level `c` in coordinate `i`. -/
def child (b : Bool) (i : Fin n) (c : ℝ) (B : BoxC n) : BoxC n :=
  if b then (update B.1 i c, B.2) else (B.1, update B.2 i c)

/-- The box of a word. -/
def box [NeZero n] (cut : List Bool → ℝ) : List Bool → BoxC n
  | [] => (0, 1)
  | b :: s => child b (coordAt s.length) (cut s) (box cut s)

/-- Validity of the cuts below level `K`: every cut lies in the middle third of its box. -/
def Valid [NeZero n] (cut : List Bool → ℝ) (K : ℕ) : Prop :=
  ∀ s : List Bool, s.length < K →
    (box (n := n) cut s).1 (coordAt s.length) +
        ((box (n := n) cut s).2 (coordAt s.length) - (box (n := n) cut s).1 (coordAt s.length)) / 3
        < cut s ∧
      cut s < (box (n := n) cut s).1 (coordAt s.length) +
        2 * ((box (n := n) cut s).2 (coordAt s.length) -
          (box (n := n) cut s).1 (coordAt s.length)) / 3

section Child

variable (b : Bool) (i : Fin n) (c : ℝ) (B : BoxC n)

theorem mem_child_set_false {x : Fin n → ℝ} (hc2 : c ≤ B.2 i) :
    x ∈ (child false i c B).set ↔ x ∈ B.set ∧ x i ≤ c := by
  simp only [BoxC.set, child, Bool.false_eq_true, if_false, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : x i ≤ c := by simpa using h2 i
    refine ⟨⟨h1, fun j ↦ ?_⟩, hi⟩
    by_cases hj : j = i
    · subst hj; exact hi.trans hc2
    · simpa [hj] using h2 j
  · rintro ⟨⟨h1, h2⟩, hi⟩
    refine ⟨h1, fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simpa [hj] using h2 j

theorem mem_child_set_true {x : Fin n → ℝ} (hc1 : B.1 i ≤ c) :
    x ∈ (child true i c B).set ↔ x ∈ B.set ∧ c ≤ x i := by
  simp only [BoxC.set, child, if_true, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : c ≤ x i := by simpa using h1 i
    refine ⟨⟨fun j ↦ ?_, h2⟩, hi⟩
    by_cases hj : j = i
    · subst hj; exact hc1.trans hi
    · simpa [hj] using h1 j
  · rintro ⟨⟨h1, h2⟩, hi⟩
    refine ⟨fun j ↦ ?_, h2⟩
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simpa [hj] using h1 j


theorem child_lt (h : ∀ j, B.1 j < B.2 j) (hc1 : B.1 i < c) (hc2 : c < B.2 i) :
    ∀ j, (child b i c B).1 j < (child b i c B).2 j := by
  intro j
  by_cases hj : j = i
  · subst hj; cases b <;> simp [child, hc1, hc2]
  · cases b <;> simp [child, hj, h j]

theorem child_set_subset (hc1 : B.1 i ≤ c) (hc2 : c ≤ B.2 i) : (child b i c B).set ⊆ B.set := by
  intro x hx
  cases b
  · exact ((mem_child_set_false i c B hc2).1 hx).1
  · exact ((mem_child_set_true i c B hc1).1 hx).1

theorem child_ioo_subset (hc1 : B.1 i ≤ c) (hc2 : c ≤ B.2 i) : (child b i c B).ioo ⊆ B.ioo := by
  intro x hx j _
  have := hx j (mem_univ j)
  by_cases hj : j = i
  · subst hj; cases b
    · simp [child] at this; exact ⟨this.1, this.2.trans_le hc2⟩
    · simp [child] at this; exact ⟨hc1.trans_lt this.1, this.2⟩
  · cases b <;> simpa [child, hj] using this

/-- The two halves cover the box. -/
theorem child_union (hc1 : B.1 i ≤ c) (hc2 : c ≤ B.2 i) :
    (child false i c B).set ∪ (child true i c B).set = B.set := by
  ext x
  rw [mem_union, mem_child_set_false i c B hc2, mem_child_set_true i c B hc1]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_total (x i) c with hx | hx
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨h, hx⟩

/-- The two open halves are disjoint. -/
theorem child_ioo_disjoint : Disjoint (child false i c B).ioo (child true i c B).ioo := by
  refine Set.disjoint_left.2 fun x h1 h2 ↦ ?_
  have a := (h1 i (mem_univ i)).2
  have b := (h2 i (mem_univ i)).1
  simp [child] at a b
  linarith

/-- The boundary of a half lies in the boundary of the box or in the wall. -/
theorem child_bdry_subset (hc1 : B.1 i ≤ c) (hc2 : c ≤ B.2 i) :
    (child b i c B).bdry ⊆ B.bdry ∪ (B.set ∩ {x | x i = c}) := by
  rintro x ⟨hx, hnot⟩
  have hxB : x ∈ B.set := child_set_subset b i c B hc1 hc2 hx
  by_cases hB : x ∈ B.ioo
  · right
    refine ⟨hxB, ?_⟩
    simp only [BoxC.ioo, Set.mem_pi, mem_univ, true_implies, mem_Ioo, not_forall,
      not_and_or, not_lt] at hnot
    obtain ⟨j, hj⟩ := hnot
    have hBj := hB j (mem_univ j)
    by_cases hji : j = i
    · subst hji
      cases b
      · rw [mem_child_set_false j c B hc2] at hx
        simp [child] at hj
        rcases hj with hj | hj
        · linarith [hBj.1]
        · exact le_antisymm hx.2 hj
      · rw [mem_child_set_true j c B hc1] at hx
        simp [child] at hj
        rcases hj with hj | hj
        · exact le_antisymm hj hx.2
        · linarith [hBj.2]
    · cases b <;> simp [child, hji] at hj <;> rcases hj with hj | hj <;> linarith [hBj.1, hBj.2]
  · exact Or.inl ⟨hxB, hB⟩

end Child

section Tree

variable [NeZero n] {cut : List Bool → ℝ} {K : ℕ}

theorem Valid.mono {K' : ℕ} (h : Valid (n := n) cut K) (hK : K' ≤ K) : Valid (n := n) cut K' :=
  fun s hs ↦ h s (hs.trans_le hK)

theorem Valid.cut_mem (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length < K) :
    (box (n := n) cut s).1 (coordAt s.length) < cut s ∧
      cut s < (box (n := n) cut s).2 (coordAt s.length) := by
  obtain ⟨h1, h2⟩ := h s hs
  constructor <;> linarith

theorem box_lt (h : Valid (n := n) cut K) :
    ∀ s : List Bool, s.length ≤ K → ∀ j, (box (n := n) cut s).1 j < (box cut s).2 j
  | [], _ => fun j ↦ by simp [box]
  | b :: s, hs => by
    have hs' : s.length < K := by simpa using hs
    have ih := box_lt h s hs'.le
    obtain ⟨h1, h2⟩ := h.cut_mem hs'
    exact child_lt b _ _ _ ih h1 h2

theorem box_cons_set_subset (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length < K)
    (b : Bool) : (box (n := n) cut (b :: s)).set ⊆ (box cut s).set := by
  obtain ⟨h1, h2⟩ := h.cut_mem hs
  exact child_set_subset b _ _ _ h1.le h2.le

theorem box_cons_ioo_subset (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length < K)
    (b : Bool) : (box (n := n) cut (b :: s)).ioo ⊆ (box cut s).ioo := by
  obtain ⟨h1, h2⟩ := h.cut_mem hs
  exact child_ioo_subset b _ _ _ h1.le h2.le

theorem box_cons_union (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length < K) :
    (box (n := n) cut (false :: s)).set ∪ (box cut (true :: s)).set = (box cut s).set := by
  obtain ⟨h1, h2⟩ := h.cut_mem hs
  exact child_union _ _ _ h1.le h2.le

theorem box_cons_bdry (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length < K) (b : Bool) :
    (box (n := n) cut (b :: s)).bdry ⊆
      (box cut s).bdry ∪ ((box cut s).set ∩ {x | x (coordAt s.length) = cut s}) := by
  obtain ⟨h1, h2⟩ := h.cut_mem hs
  exact child_bdry_subset b _ _ _ h1.le h2.le

theorem box_set_subset_of_suffix (h : Valid (n := n) cut K) {s : List Bool} :
    ∀ u : List Bool, (u ++ s).length ≤ K → (box (n := n) cut (u ++ s)).set ⊆ (box cut s).set
  | [], _ => le_rfl
  | b :: u, hu => by
    have hu' : (u ++ s).length < K := by simpa using hu
    exact (box_cons_set_subset h hu' b).trans (box_set_subset_of_suffix h u hu'.le)

theorem box_ioo_subset_of_suffix (h : Valid (n := n) cut K) {s : List Bool} :
    ∀ u : List Bool, (u ++ s).length ≤ K → (box (n := n) cut (u ++ s)).ioo ⊆ (box cut s).ioo
  | [], _ => le_rfl
  | b :: u, hu => by
    have hu' : (u ++ s).length < K := by simpa using hu
    exact (box_cons_ioo_subset h hu' b).trans (box_ioo_subset_of_suffix h u hu'.le)

theorem box_set_subset_cube (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K) :
    (box (n := n) cut s).set ⊆ Icc 0 1 := by
  have := box_set_subset_of_suffix h (s := []) s (by simpa using hs)
  simpa [box, BoxC.set] using this

/-- Boxes of the same level have disjoint interiors. -/
theorem box_ioo_disjoint (h : Valid (n := n) cut K) :
    ∀ s t : List Bool, s.length = t.length → t.length ≤ K → s ≠ t →
      Disjoint (box (n := n) cut s).ioo (box cut t).ioo
  | [], [], _, _, hne => absurd rfl hne
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | b :: s, b' :: t, hl, ht, hne => by
    have hl' : s.length = t.length := by simpa using hl
    have ht' : t.length < K := by simpa using ht
    by_cases hst : s = t
    · subst hst
      have hb : b ≠ b' := fun hb ↦ hne (by rw [hb])
      cases b <;> cases b'
      · exact absurd rfl hb
      · exact child_ioo_disjoint _ _ _
      · exact (child_ioo_disjoint _ _ _).symm
      · exact absurd rfl hb
    · exact ((box_ioo_disjoint h s t hl' ht'.le hst).mono (box_cons_ioo_subset h (hl' ▸ ht') b)
        (box_cons_ioo_subset h ht' b'))

/-- Boxes of every level up to `K` cover the cube. -/
theorem exists_mem_box (h : Valid (n := n) cut K) {x : Fin n → ℝ} (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    ∀ k ≤ K, ∃ s : List Bool, s.length = k ∧ x ∈ (box (n := n) cut s).set
  | 0, _ => ⟨[], rfl, by simpa [box, BoxC.set] using hx⟩
  | k + 1, hk => by
    obtain ⟨s, hs, hxs⟩ := exists_mem_box h hx k (by omega)
    have hlt : s.length < K := by omega
    rw [← box_cons_union h hlt] at hxs
    rcases hxs with hxs | hxs
    · exact ⟨false :: s, by simp [hs], hxs⟩
    · exact ⟨true :: s, by simp [hs], hxs⟩

/-- The boundary of a box does not meet the interior of any box of a deeper or equal level. -/
theorem box_bdry_disjoint_ioo (h : Valid (n := n) cut K) {s t : List Bool}
    (hst : s.length ≤ t.length) (ht : t.length ≤ K) :
    Disjoint (box (n := n) cut s).bdry (box cut t).ioo := by
  set u := t.drop (t.length - s.length) with hu
  have hul : u.length = s.length := by simp [hu]; omega
  have hsub : (box (n := n) cut t).ioo ⊆ (box cut u).ioo := by
    have ht' : t = t.take (t.length - s.length) ++ u := (List.take_append_drop _ _).symm
    have hle : (t.take (t.length - s.length) ++ u).length ≤ K := by rw [← ht']; exact ht
    have := box_ioo_subset_of_suffix h (s := u) (t.take (t.length - s.length)) hle
    rw [← ht'] at this
    exact this
  refine Disjoint.mono_right hsub ?_
  by_cases hus : u = s
  · rw [hus]
    exact Set.disjoint_left.2 fun x hx hx' ↦ hx.2 hx'
  · have hd := box_ioo_disjoint h s u hul.symm (hul ▸ hst.trans ht) (Ne.symm hus)
    exact (BoxC.disjoint_set_ioo (box_lt h s (hst.trans ht)) hd).mono_left sdiff_subset

end Tree

section Sides

variable [NeZero n] {cut : List Bool → ℝ} {K : ℕ}

/-- How many of the levels `0, …, k - 1` cut the coordinate `j`. -/
def cnt (j : Fin n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt j k + if coordAt (n := n) k = j then 1 else 0

theorem cnt_mono (j : Fin n) : Monotone (cnt j) :=
  monotone_nat_of_le_succ fun k ↦ by simp only [cnt]; omega

theorem cnt_mul_add (j : Fin n) (q : ℕ) :
    ∀ r ≤ n, cnt j (q * n + r) = cnt j (q * n) + if j.val < r then 1 else 0
  | 0, _ => by simp
  | r + 1, hr => by
    rw [← add_assoc, cnt, cnt_mul_add j q r (by omega)]
    have hc : coordAt (n := n) (q * n + r) = j ↔ j.val = r := by
      rw [coordAt, Fin.ext_iff]
      simp only
      rw [Nat.mul_add_mod_of_lt (by omega)]
      omega
    by_cases hjr : j.val = r
    · rw [if_pos (hc.2 hjr), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (fun h ↦ hjr (hc.1 h))]
      by_cases hlt : j.val < r
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

theorem cnt_mul (j : Fin n) : ∀ q, cnt j (q * n) = q
  | 0 => by simp [cnt]
  | q + 1 => by
    rw [add_mul, one_mul, cnt_mul_add j q n le_rfl, cnt_mul j q, if_pos j.isLt]

theorem div_le_cnt (j : Fin n) (k : ℕ) : k / n ≤ cnt j k := by
  calc k / n = cnt j (k / n * n) := (cnt_mul j _).symm
    _ ≤ cnt j k := cnt_mono j (Nat.div_mul_le_self k n)

theorem side_le (h : Valid (n := n) cut K) :
    ∀ s : List Bool, s.length ≤ K → ∀ j,
      (box (n := n) cut s).2 j - (box cut s).1 j ≤ (2 / 3 : ℝ) ^ cnt j s.length
  | [], _ => fun j ↦ by simp [box, cnt]
  | b :: s, hs => fun j ↦ by
    have hs' : s.length < K := by simpa using hs
    have ih := side_le h s hs'.le j
    obtain ⟨h1, h2⟩ := h s hs'
    simp only [List.length_cons, cnt, pow_add]
    by_cases hj : coordAt (n := n) s.length = j
    · subst hj
      rw [if_pos rfl, pow_one]
      cases b <;> simp only [box, child, Bool.false_eq_true, if_false, if_true, update_self] <;>
        nlinarith
    · rw [if_neg hj, pow_zero, mul_one]
      cases b <;> simpa [box, child, Ne.symm hj] using ih

/-- Deep boxes are small. -/
theorem exists_level_dist_lt (h : Valid (n := n) cut K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ s : List Bool, k₀ ≤ s.length → s.length ≤ K →
      ∀ x ∈ (box (n := n) cut s).set, ∀ y ∈ (box (n := n) cut s).set, dist x y < δ := by
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨q * n, fun s hk hs x hx y hy ↦ ?_⟩
  have hside : ∀ j, (box (n := n) cut s).2 j - (box cut s).1 j ≤ (2 / 3 : ℝ) ^ q := by
    intro j
    refine (side_le h s hs j).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
    calc q = q * n / n := by rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne n))]
      _ ≤ s.length / n := Nat.div_le_div_right hk
      _ ≤ cnt j s.length := div_le_cnt j _
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun j ↦ ?_) hq
  rw [Real.dist_eq, abs_le]
  have := hside j
  constructor <;> linarith [hx.1 j, hx.2 j, hy.1 j, hy.2 j]

end Sides

end OxtobyUlam
