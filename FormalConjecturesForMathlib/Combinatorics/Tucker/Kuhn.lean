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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kuhn simplices as chains of spread at most one

A *Kuhn simplex* is a nonempty finite set of integer points that is a chain for the coordinatewise
order and has spread at most one in every coordinate. (Remark, not formalised here: these are
exactly the faces of the simplices of the Kuhn (Freudenthal) triangulation of the unit cubes of
`ℤⁿ`.)

## Main statements

* `Tucker.card_cofacets` (pseudomanifold property): in an integer box of dimension `k` (some
  coordinates free in intervals `[aᵢ, bᵢ]`, `aᵢ < bᵢ`, the others fixed), a Kuhn simplex with `k`
  points has exactly two extensions by one point of the box, or exactly one when it lies in a facet
  of the box.

The proof uses the size `S x = ∑ᵢ xᵢ`, which is strictly monotone, hence injective on a chain.
On a Kuhn simplex, `x ↦ S x - S lo` is injective (`Tucker.IsKSimplex.injOn_sz_sub_sz_lo`) with
values in `[0, d]`, `d` the number of spread coordinates
(`Tucker.IsKSimplex.image_sz_sub_sz_lo_subset`), so with `d` points exactly one size is missing
(`Tucker.IsKSimplex.exists_missing_sz`). When every box coordinate is spread, the new points are
`u + eᵢ` for the points `u`, `w` around the missing size and the two coordinates where `u i < w i`
(`Tucker.IsKSimplex.cofacets_full`, `Tucker.IsKSimplex.card_filter_lt_eq_of_sz_eq`). When one box
coordinate `j` is constant on the simplex (`Tucker.IsKSimplex.cofacets_flat`), a new point of the
box agrees with the simplex off `j` (`Tucker.IsKSimplex.apply_eq_lo_of_mem_box`), hence is
`lo - e_j` or `hi + e_j` (`Tucker.IsKSimplex.eq_lo_sub_single_or_eq_hi_add_single`), and both of
these extend the simplex (`Tucker.IsKSimplex.notMem_and_isKSimplex_insert_of_eq_or_eq`).
The case `lo - e_j` (`Tucker.IsKSimplex.eq_lo_sub_single_of_insert`) is assembled from
`Tucker.IsKSimplex.apply_eq_lo_of_insert` (the new point agrees with `lo` off `j`),
`Tucker.IsKSimplex.apply_eq_lo_sub_one_of_insert` (it is one less than `lo` at `j`) and
`Tucker.eq_sub_single_of_forall_ne`.
The case `hi + e_j` (`Tucker.IsKSimplex.eq_hi_add_single_of_insert`) is assembled from
`Tucker.IsKSimplex.apply_eq_hi_of_insert` (the new point agrees with `hi` off `j`),
`Tucker.IsKSimplex.apply_eq_hi_add_one_of_insert` (it exceeds `hi` by one at `j`) and
`Tucker.eq_add_single_of_forall_ne`.

## References

* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. (2) 43
  (1942), 580–582.
* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4 (1960), 518–524.
-/

@[expose] public section

namespace Tucker

open Finset

variable {n : ℕ}

/-- A Kuhn simplex: a nonempty finite chain of integer points with spread at most one. -/
structure IsKSimplex (σ : Finset (Fin n → ℤ)) : Prop where
  nonempty : σ.Nonempty
  chain : ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x
  spread : ∀ x ∈ σ, ∀ y ∈ σ, ∀ i, x i ≤ y i + 1

/-- The size of an integer point. -/
def sz (x : Fin n → ℤ) : ℤ := ∑ i, x i

lemma sz_le_sz {x y : Fin n → ℤ} (h : x ≤ y) : sz x ≤ sz y :=
  Finset.sum_le_sum fun i _ ↦ h i

lemma sz_lt_sz {x y : Fin n → ℤ} (h : x ≤ y) (hne : x ≠ y) : sz x < sz y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hne (funext hc)
  exact Finset.sum_lt_sum (fun i _ ↦ h i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩

lemma eq_of_le_of_sz_eq {x y : Fin n → ℤ} (h : x ≤ y) (hs : sz x = sz y) : x = y := by
  by_contra hne
  exact (sz_lt_sz h hne).ne hs

lemma sz_sub_single (x : Fin n → ℤ) (j : Fin n) : sz (x - Pi.single j 1) = sz x - 1 := by
  simp [sz, Finset.sum_sub_distrib]

lemma sz_add_single (x : Fin n → ℤ) (j : Fin n) : sz (x + Pi.single j 1) = sz x + 1 := by
  simp [sz, Finset.sum_add_distrib]

/-- If `p` agrees with `q` off `j` and `p j = q j + 1`, then `p = q + e_j`. -/
lemma eq_add_single_of_forall_ne {ι : Type*} [DecidableEq ι] {p q : ι → ℤ} {j : ι}
    (hother : ∀ i, i ≠ j → p i = q i) (hj : p j = q j + 1) : p = q + Pi.single j 1 := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · simp [hij, hother i hij]

/-- If `p` agrees with `q` off `j` and `p j = q j - 1`, then `p = q - e_j`. -/
lemma eq_sub_single_of_forall_ne {ι : Type*} [DecidableEq ι] {p q : ι → ℤ} {j : ι}
    (hother : ∀ i, i ≠ j → p i = q i) (hj : p j = q j - 1) : p = q - Pi.single j 1 := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · simp [hij, hother i hij]

namespace IsKSimplex

variable {σ : Finset (Fin n → ℤ)}

/-- The least point of a Kuhn simplex. -/
noncomputable def lo (h : IsKSimplex σ) : Fin n → ℤ := σ.inf' h.nonempty id

/-- The greatest point of a Kuhn simplex. -/
noncomputable def hi (h : IsKSimplex σ) : Fin n → ℤ := σ.sup' h.nonempty id

variable (h : IsKSimplex σ)
include h

lemma lo_mem : h.lo ∈ σ :=
  Finset.inf'_mem (σ : Set (Fin n → ℤ)) (fun x hx y hy ↦ by
    rcases h.chain x hx y hy with hxy | hxy
    · rw [inf_eq_left.2 hxy]; exact hx
    · rw [inf_eq_right.2 hxy]; exact hy) σ h.nonempty id fun _ hx ↦ hx

lemma hi_mem : h.hi ∈ σ :=
  Finset.sup'_mem (σ : Set (Fin n → ℤ)) (fun x hx y hy ↦ by
    rcases h.chain x hx y hy with hxy | hxy
    · rw [sup_eq_right.2 hxy]; exact hy
    · rw [sup_eq_left.2 hxy]; exact hx) σ h.nonempty id fun _ hx ↦ hx

lemma lo_le {x : Fin n → ℤ} (hx : x ∈ σ) : h.lo ≤ x := Finset.inf'_le id hx

lemma le_hi {x : Fin n → ℤ} (hx : x ∈ σ) : x ≤ h.hi := Finset.le_sup' id hx

lemma hi_le_lo_add_one (i : Fin n) : h.hi i ≤ h.lo i + 1 :=
  h.spread _ h.hi_mem _ h.lo_mem i

lemma eq_of_sz_eq {x y : Fin n → ℤ} (hx : x ∈ σ) (hy : y ∈ σ) (hs : sz x = sz y) : x = y := by
  rcases h.chain x hx y hy with hxy | hxy
  · exact eq_of_le_of_sz_eq hxy hs
  · exact (eq_of_le_of_sz_eq hxy hs.symm).symm

/-- In a Kuhn simplex, a point of smaller size lies below. -/
lemma le_of_sz_le {x y : Fin n → ℤ} (hx : x ∈ σ) (hy : y ∈ σ) (hs : sz x ≤ sz y) : x ≤ y := by
  rcases h.chain x hx y hy with hxy | hxy
  · exact hxy
  · rw [eq_of_le_of_sz_eq hxy (le_antisymm (sz_le_sz hxy) hs)]

/-- Adding a point keeps a Kuhn simplex iff the point is comparable with every point and within
spread one of it. -/
lemma insert_iff (p : Fin n → ℤ) :
    IsKSimplex (insert p σ) ↔ ∀ x ∈ σ, (p ≤ x ∨ x ≤ p) ∧ ∀ i, p i ≤ x i + 1 ∧ x i ≤ p i + 1 := by
  constructor
  · intro hp x hx
    refine ⟨hp.chain p (mem_insert_self _ _) x (mem_insert_of_mem hx), fun i ↦
      ⟨hp.spread p (mem_insert_self _ _) x (mem_insert_of_mem hx) i,
        hp.spread x (mem_insert_of_mem hx) p (mem_insert_self _ _) i⟩⟩
  · intro hp
    refine ⟨insert_nonempty _ _, fun x hx y hy ↦ ?_, fun x hx y hy i ↦ ?_⟩
    · rcases mem_insert.1 hx with hxp | hxσ <;> rcases mem_insert.1 hy with hyp | hyσ
      · rw [hxp, hyp]; exact Or.inl le_rfl
      · rw [hxp]; exact (hp y hyσ).1
      · rw [hyp]; exact (hp x hxσ).1.symm
      · exact h.chain x hxσ y hyσ
    · rcases mem_insert.1 hx with hxp | hxσ <;> rcases mem_insert.1 hy with hyp | hyσ
      · rw [hxp, hyp]; linarith
      · rw [hxp]; exact ((hp y hyσ).2 i).1
      · rw [hyp]; exact ((hp x hxσ).2 i).2
      · exact h.spread x hxσ y hyσ i

end IsKSimplex

/-- Integer points of a box: coordinates in `I` range over `[a i, b i]`, the others equal `z i`. -/
noncomputable def box (I : Finset (Fin n)) (a b z : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ if i ∈ I then Finset.Icc (a i) (b i) else {z i}

lemma mem_box {I : Finset (Fin n)} {a b z x : Fin n → ℤ} :
    x ∈ box I a b z ↔ (∀ i ∈ I, a i ≤ x i ∧ x i ≤ b i) ∧ ∀ i ∉ I, x i = z i := by
  simp only [box, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have := h i
      rwa [if_pos hi, Finset.mem_Icc] at this
    · have := h i
      rwa [if_neg hi, Finset.mem_singleton] at this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ I
    · rw [if_pos hi, Finset.mem_Icc]
      exact h1 i hi
    · rw [if_neg hi, Finset.mem_singleton]
      exact h2 i hi

/-- Boxes are order-convex. -/
lemma mem_box_of_le_of_le {I : Finset (Fin n)} {a b z u w p : Fin n → ℤ} (hu : u ∈ box I a b z)
    (hw : w ∈ box I a b z) (hup : u ≤ p) (hpw : p ≤ w) : p ∈ box I a b z := by
  refine mem_box.2 ⟨fun l hl ↦ ⟨((mem_box.1 hu).1 l hl).1.trans (hup l),
    (hpw l).trans ((mem_box.1 hw).1 l hl).2⟩, fun l hl ↦ ?_⟩
  have h1 := (mem_box.1 hu).2 l hl
  have h2 := (mem_box.1 hw).2 l hl
  have h3 : u l ≤ p l := hup l
  have h4 : p l ≤ w l := hpw l
  omega

/-- Lowering a box direction by one keeps a point in the box iff it stays above the lower end. -/
lemma sub_single_mem_box_iff {I : Finset (Fin n)} {a b z x : Fin n → ℤ} (hx : x ∈ box I a b z)
    {j : Fin n} (hj : j ∈ I) : x - Pi.single j 1 ∈ box I a b z ↔ a j < x j := by
  obtain ⟨h1, h2⟩ := mem_box.1 hx
  rw [mem_box]
  constructor
  · rintro ⟨h3, -⟩
    have := (h3 j hj).1
    simp at this
    omega
  · intro hlt
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        have := h1 i hi
        simp only [Pi.sub_apply, Pi.single_eq_same]
        constructor <;> omega
      · simp [hij]
        exact h1 i hi
    · have hij : i ≠ j := fun h0 ↦ hi (h0 ▸ hj)
      simp [hij]
      exact h2 i hi

/-- Raising a box direction by one keeps a point in the box iff it stays below the upper end. -/
lemma add_single_mem_box_iff {I : Finset (Fin n)} {a b z x : Fin n → ℤ} (hx : x ∈ box I a b z)
    {j : Fin n} (hj : j ∈ I) : x + Pi.single j 1 ∈ box I a b z ↔ x j < b j := by
  obtain ⟨h1, h2⟩ := mem_box.1 hx
  rw [mem_box]
  constructor
  · rintro ⟨h3, -⟩
    have := (h3 j hj).2
    simp at this
    omega
  · intro hlt
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        have := h1 i hi
        simp only [Pi.add_apply, Pi.single_eq_same]
        constructor <;> omega
      · simp [hij]
        exact h1 i hi
    · have hij : i ≠ j := fun h0 ↦ hi (h0 ▸ hj)
      simp [hij]
      exact h2 i hi

/-- A vector with entries in `{0, 1}` has sum equal to the number of its entries `1`. -/
lemma sum_eq_card_of_zero_one {v : Fin n → ℤ} (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ 1) :
    ∑ i, v i = ((univ.filter fun i ↦ 0 < v i).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := h0 i
  have := h1 i
  split_ifs with h
  · push_cast
    omega
  · push_cast
    omega

/-- If `u ≤ w` and `w` exceeds `u` by at most one in every coordinate, the number of coordinates
where `u < w` is the difference of sizes. -/
lemma card_filter_lt_eq_sz_sub {u w : Fin n → ℤ} (huw : u ≤ w) (hwu : ∀ i, w i ≤ u i + 1) :
    ((univ.filter fun i ↦ u i < w i).card : ℤ) = sz w - sz u := by
  have := sum_eq_card_of_zero_one (v := fun i ↦ w i - u i)
    (fun i ↦ by have : u i ≤ w i := huw i; omega) (fun i ↦ by have := hwu i; omega)
  simp only [sub_pos] at this
  rw [← this, Finset.sum_sub_distrib]
  rfl

namespace IsKSimplex

variable {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ)
include h

lemma spread_cases (i : Fin n) : h.hi i = h.lo i ∨ h.hi i = h.lo i + 1 := by
  have h1 := h.hi_le_lo_add_one i
  have h2 : h.lo i ≤ h.hi i := h.lo_le h.hi_mem i
  omega

/-- The size of the top point exceeds that of the bottom point by the number of spread
coordinates. -/
lemma sz_hi_eq : sz h.hi = sz h.lo + ((univ.filter fun i ↦ h.lo i < h.hi i).card : ℤ) := by
  rw [card_filter_lt_eq_sz_sub (h.lo_le h.hi_mem) h.hi_le_lo_add_one]
  ring

/-- Sizes of the points of a Kuhn simplex are distinct and lie between those of its ends, so the
simplex has at most `(number of spread coordinates) + 1` points; the size map is injective. -/
lemma card_le : σ.card ≤ (univ.filter fun i ↦ h.lo i < h.hi i).card + 1 := by
  set d := (univ.filter fun i ↦ h.lo i < h.hi i).card
  have hinj : Set.InjOn (fun x ↦ sz x - sz h.lo) σ := fun x hx y hy hxy ↦
    h.eq_of_sz_eq hx hy (by simpa using hxy)
  have hmaps : ∀ x ∈ σ, (fun x ↦ sz x - sz h.lo) x ∈ Finset.Icc (0 : ℤ) d := fun x hx ↦ by
    have h1 := sz_le_sz (h.lo_le hx)
    have h2 := sz_le_sz (h.le_hi hx)
    have h3 := h.sz_hi_eq
    simp only [Finset.mem_Icc]
    constructor <;> linarith
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

end IsKSimplex

namespace IsKSimplex

variable {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ)
include h

/-- If a Kuhn simplex has `d + 1` points, where `d` is the number of spread coordinates, every size
between those of its ends is attained. -/
lemma exists_sz_eq (hc : σ.card = (univ.filter fun i ↦ h.lo i < h.hi i).card + 1) {t : ℤ}
    (ht1 : sz h.lo ≤ t) (ht2 : t ≤ sz h.hi) : ∃ x ∈ σ, sz x = t := by
  set d := (univ.filter fun i ↦ h.lo i < h.hi i).card
  have hsub : σ.image (fun x ↦ sz x - sz h.lo) ⊆ Finset.Icc (0 : ℤ) d := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have h1 := sz_le_sz (h.lo_le hx)
    have h2 := sz_le_sz (h.le_hi hx)
    have h3 := h.sz_hi_eq
    simp only [Finset.mem_Icc]
    constructor <;> linarith
  have hinj : Set.InjOn (fun x ↦ sz x - sz h.lo) σ := fun x hx y hy hxy ↦
    h.eq_of_sz_eq hx hy (by simpa using hxy)
  have hcardimg : (σ.image (fun x ↦ sz x - sz h.lo)).card = d + 1 := by
    rw [Finset.card_image_of_injOn hinj, hc]
  have heq : σ.image (fun x ↦ sz x - sz h.lo) = Finset.Icc (0 : ℤ) d :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcardimg])
  have h3 := h.sz_hi_eq
  have hmem : t - sz h.lo ∈ Finset.Icc (0 : ℤ) d := by
    simp only [Finset.mem_Icc]
    constructor <;> linarith
  rw [← heq] at hmem
  obtain ⟨x, hx, hxt⟩ := Finset.mem_image.1 hmem
  exact ⟨x, hx, by linarith⟩

/-- The bottom point lowered by a unit vector is not in the simplex. -/
lemma lo_sub_single_notMem (j : Fin n) : h.lo - Pi.single j 1 ∉ σ := fun hmem ↦ by
  have := sz_le_sz (h.lo_le hmem)
  rw [sz_sub_single] at this
  linarith

/-- The top point raised by a unit vector is not in the simplex. -/
lemma hi_add_single_notMem (j : Fin n) : h.hi + Pi.single j 1 ∉ σ := fun hmem ↦ by
  have := sz_le_sz (h.le_hi hmem)
  rw [sz_add_single] at this
  linarith

/-- Lowering the bottom point in a constant coordinate gives a point that extends the simplex. -/
lemma isKSimplex_insert_lo_sub_single {j : Fin n} (hj : h.hi j = h.lo j) :
    IsKSimplex (insert (h.lo - Pi.single j 1) σ) := by
  rw [h.insert_iff]
  intro x hx
  have hxj : x j = h.lo j := by
    have h1 : h.lo j ≤ x j := h.lo_le hx j
    have h2 : x j ≤ h.hi j := h.le_hi hx j
    omega
  refine ⟨Or.inl fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have : h.lo i ≤ x i := h.lo_le hx i
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]; omega
  · have : h.lo i ≤ x i := h.lo_le hx i
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]; omega
  · have h1 : x i ≤ h.hi i := h.le_hi hx i
    have h2 := h.hi_le_lo_add_one i
    by_cases hij : i = j
    · subst hij
      simp; omega
    · simp [hij]; omega

/-- Raising the top point in a constant coordinate gives a point that extends the simplex. -/
lemma isKSimplex_insert_hi_add_single {j : Fin n} (hj : h.hi j = h.lo j) :
    IsKSimplex (insert (h.hi + Pi.single j 1) σ) := by
  rw [h.insert_iff]
  intro x hx
  have hxj : x j = h.lo j := by
    have h1 : h.lo j ≤ x j := h.lo_le hx j
    have h2 : x j ≤ h.hi j := h.le_hi hx j
    omega
  refine ⟨Or.inr fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have : x i ≤ h.hi i := h.le_hi hx i
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]; omega
  · have h1 : h.lo i ≤ x i := h.lo_le hx i
    have h2 := h.hi_le_lo_add_one i
    by_cases hij : i = j
    · subst hij
      simp; omega
    · simp [hij]; omega
  · have : x i ≤ h.hi i := h.le_hi hx i
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]; omega

/-- A new point below the bottom point that agrees with the simplex on its constant coordinates
other than `j` agrees with the bottom point off `j`. -/
lemma apply_eq_lo_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hle : p ≤ h.lo)
    {j : Fin n} (hfix : ∀ i, i ≠ j → h.hi i = h.lo i → p i = h.lo i) :
    ∀ i, i ≠ j → p i = h.lo i := fun i hij ↦ by
  rcases h.spread_cases i with hc | hc
  · exact hfix i hij hc
  · have h1 := (((h.insert_iff p).1 hp _ h.hi_mem).2 i).2
    have h2 : p i ≤ h.lo i := hle i
    omega

/-- A new point below the bottom point that agrees with it off a constant coordinate `j` is one
less than it in coordinate `j`. -/
lemma apply_eq_lo_sub_one_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ))
    (hpσ : p ∉ σ) (hle : p ≤ h.lo) {j : Fin n} (hj : h.hi j = h.lo j)
    (hother : ∀ i, i ≠ j → p i = h.lo i) : p j = h.lo j - 1 := by
  have h1 := (((h.insert_iff p).1 hp _ h.hi_mem).2 j).2
  have h2 : p j ≤ h.lo j := hle j
  rcases (by omega : p j = h.lo j ∨ p j = h.lo j - 1) with h3 | h3
  · refine absurd ?_ hpσ
    have : p = h.lo := funext fun i ↦ by
      by_cases hij : i = j
      · rw [hij, h3]
      · exact hother i hij
    rw [this]
    exact h.lo_mem
  · exact h3

/-- A new point below the bottom point that agrees with the simplex on its constant coordinates
other than a constant coordinate `j` is the bottom point lowered in coordinate `j`. -/
lemma eq_lo_sub_single_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hpσ : p ∉ σ)
    (hle : p ≤ h.lo) {j : Fin n} (hj : h.hi j = h.lo j)
    (hfix : ∀ i, i ≠ j → h.hi i = h.lo i → p i = h.lo i) : p = h.lo - Pi.single j 1 := by
  have hother := h.apply_eq_lo_of_insert hp hle hfix
  exact eq_sub_single_of_forall_ne hother (h.apply_eq_lo_sub_one_of_insert hp hpσ hle hj hother)

/-- A new point above the top point that agrees with the simplex on its constant coordinates
other than `j` agrees with the top point off `j`. -/
lemma apply_eq_hi_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hge : h.hi ≤ p)
    {j : Fin n} (hfix : ∀ i, i ≠ j → h.hi i = h.lo i → p i = h.lo i) :
    ∀ i, i ≠ j → p i = h.hi i := fun i hij ↦ by
  rcases h.spread_cases i with hc | hc
  · rw [hc]
    exact hfix i hij hc
  · have h1 := (((h.insert_iff p).1 hp _ h.lo_mem).2 i).1
    have h2 : h.hi i ≤ p i := hge i
    omega

/-- A new point above the top point that agrees with it off a constant coordinate `j` exceeds it
by one in coordinate `j`. -/
lemma apply_eq_hi_add_one_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ))
    (hpσ : p ∉ σ) (hge : h.hi ≤ p) {j : Fin n} (hj : h.hi j = h.lo j)
    (hother : ∀ i, i ≠ j → p i = h.hi i) : p j = h.hi j + 1 := by
  have h1 := (((h.insert_iff p).1 hp _ h.lo_mem).2 j).1
  have h2 : h.hi j ≤ p j := hge j
  rcases (by omega : p j = h.hi j ∨ p j = h.hi j + 1) with h3 | h3
  · refine absurd ?_ hpσ
    have : p = h.hi := funext fun i ↦ by
      by_cases hij : i = j
      · rw [hij, h3]
      · exact hother i hij
    rw [this]
    exact h.hi_mem
  · exact h3

/-- A new point above the top point that agrees with the simplex on its constant coordinates
other than a constant coordinate `j` is the top point raised in coordinate `j`. -/
lemma eq_hi_add_single_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hpσ : p ∉ σ)
    (hge : h.hi ≤ p) {j : Fin n} (hj : h.hi j = h.lo j)
    (hfix : ∀ i, i ≠ j → h.hi i = h.lo i → p i = h.lo i) : p = h.hi + Pi.single j 1 := by
  have hother := h.apply_eq_hi_of_insert hp hge hfix
  exact eq_add_single_of_forall_ne hother (h.apply_eq_hi_add_one_of_insert hp hpσ hge hj hother)

/-- If a Kuhn simplex has `d + 1` points, where `d` is the number of spread coordinates, a point
between its ends that extends it already belongs to it. -/
lemma mem_of_insert_of_le_of_le (hc : σ.card = (univ.filter fun i ↦ h.lo i < h.hi i).card + 1)
    {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hlo : h.lo ≤ p) (hhi : p ≤ h.hi) : p ∈ σ := by
  obtain ⟨x, hx, hxs⟩ := h.exists_sz_eq hc (sz_le_sz hlo) (sz_le_sz hhi)
  rcases ((h.insert_iff p).1 hp x hx).1 with h1 | h1
  · rw [eq_of_le_of_sz_eq h1 hxs.symm]
    exact hx
  · rw [← eq_of_le_of_sz_eq h1 hxs]
    exact hx

/-- If every box direction other than `j` is spread in a Kuhn simplex lying in the box, a point of
the box agrees with the simplex on every constant coordinate other than `j`. -/
lemma apply_eq_lo_of_mem_box {I : Finset (Fin n)} {a b z : Fin n → ℤ}
    (hB : ∀ x ∈ σ, x ∈ box I a b z) {j : Fin n} (hD : ∀ i ∈ I, i ≠ j → h.lo i < h.hi i)
    {p : Fin n → ℤ} (hpB : p ∈ box I a b z) : ∀ i, i ≠ j → h.hi i = h.lo i → p i = h.lo i :=
  fun i hij hi ↦ by
    have hiI : i ∉ I := fun hiI ↦ by
      have := hD i hiI hij
      omega
    rw [(mem_box.1 hpB).2 i hiI, (mem_box.1 (hB _ h.lo_mem)).2 i hiI]

/-- Let a Kuhn simplex with `d + 1` points, `d` the number of spread coordinates, be constant in
coordinate `j`. A new point that extends it and agrees with it on the other constant coordinates
is `lo - e_j` or `hi + e_j`. -/
lemma eq_lo_sub_single_or_eq_hi_add_single {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ))
    (hpσ : p ∉ σ) {j : Fin n} (hj : h.hi j = h.lo j)
    (hc : σ.card = (univ.filter fun i ↦ h.lo i < h.hi i).card + 1)
    (hfix : ∀ i, i ≠ j → h.hi i = h.lo i → p i = h.lo i) :
    p = h.lo - Pi.single j 1 ∨ p = h.hi + Pi.single j 1 := by
  have hcomp := (h.insert_iff p).1 hp
  rcases (hcomp _ h.lo_mem).1 with hle | hge
  · exact Or.inl (h.eq_lo_sub_single_of_insert hp hpσ hle hj hfix)
  · rcases (hcomp _ h.hi_mem).1 with hle' | hge'
    · exact absurd (h.mem_of_insert_of_le_of_le hc hp hge hle') hpσ
    · exact Or.inr (h.eq_hi_add_single_of_insert hp hpσ hge' hj hfix)

/-- If a Kuhn simplex is constant in coordinate `j`, the points `lo - e_j` and `hi + e_j` are new
and extend it. -/
lemma notMem_and_isKSimplex_insert_of_eq_or_eq {j : Fin n} (hj : h.hi j = h.lo j)
    {p : Fin n → ℤ} (hp : p = h.lo - Pi.single j 1 ∨ p = h.hi + Pi.single j 1) :
    p ∉ σ ∧ IsKSimplex (insert p σ) := by
  rcases hp with rfl | rfl
  · exact ⟨h.lo_sub_single_notMem j, h.isKSimplex_insert_lo_sub_single hj⟩
  · exact ⟨h.hi_add_single_notMem j, h.isKSimplex_insert_hi_add_single hj⟩

open Classical in
/-- **Flat case** of the pseudomanifold lemma: the simplex lies in the hyperplane `x_j = lo_j`, and
the only possible new points are `lo - e_j` and `hi + e_j`. -/
lemma cofacets_flat {I : Finset (Fin n)} {a b z : Fin n → ℤ}
    (hB : ∀ x ∈ σ, x ∈ box I a b z) {j : Fin n}
    (hD : ∀ i ∈ I, i ≠ j → h.lo i < h.hi i) (hj : h.hi j = h.lo j)
    (hc : σ.card = (univ.filter fun i ↦ h.lo i < h.hi i).card + 1) :
    ((box I a b z).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ)) =
      ({h.lo - Pi.single j 1, h.hi + Pi.single j 1} : Finset (Fin n → ℤ)).filter
        (· ∈ box I a b z) := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hpB, hpσ, hps⟩ ↦ ⟨h.eq_lo_sub_single_or_eq_hi_add_single hps hpσ hj hc
      (h.apply_eq_lo_of_mem_box hB hD hpB), hpB⟩,
    fun ⟨hp, hpB⟩ ↦ ⟨hpB, h.notMem_and_isKSimplex_insert_of_eq_or_eq hj hp⟩⟩

end IsKSimplex

/-- A vector with entries in `{0, 1}` and sum `1` is a unit vector. -/
lemma exists_single_of_sum_one {v : Fin n → ℤ} (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ 1)
    (hs : ∑ i, v i = 1) : ∃ i, v = Pi.single i 1 := by
  rw [sum_eq_card_of_zero_one h0 h1] at hs
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by exact_mod_cast hs)
  refine ⟨i, funext fun l ↦ ?_⟩
  have hl : l ∈ univ.filter (fun i ↦ 0 < v i) ↔ l = i := by rw [hi, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  by_cases hli : l = i
  · subst hli
    have := hl.2 rfl
    have := h1 l
    simp only [Pi.single_eq_same]
    omega
  · have := h0 l
    have h2 : ¬ 0 < v l := fun h ↦ hli (hl.1 h)
    simp only [Pi.single_apply, hli, if_false]
    omega

lemma le_add_single (u : Fin n → ℤ) (i : Fin n) : u ≤ u + Pi.single i 1 := fun l ↦ by
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

lemma add_single_le {u w : Fin n → ℤ} (huw : u ≤ w) {i : Fin n} (hi : u i < w i) :
    u + Pi.single i 1 ≤ w := fun l ↦ by
  by_cases hl : l = i
  · subst hl; simp; omega
  · simp [hl]; exact huw l

lemma add_single_injective (u : Fin n → ℤ) : Function.Injective fun i ↦ u + Pi.single i 1 :=
  fun i i' hii' ↦ by
    have := congrFun hii' i
    by_contra hne
    simp [hne] at this

/-- A point between `u` and `w`, where `w` exceeds `u` by at most one in every coordinate, whose
size exceeds that of `u` by one is `u` plus a unit vector at a coordinate where `u < w`. -/
lemma exists_eq_add_single {u p w : Fin n → ℤ} (hup : u ≤ p) (hpw : p ≤ w)
    (hwu : ∀ i, w i ≤ u i + 1) (hs : sz p = sz u + 1) :
    ∃ i, u i < w i ∧ p = u + Pi.single i 1 := by
  obtain ⟨i, hi⟩ := exists_single_of_sum_one (v := p - u)
    (fun l ↦ by have : u l ≤ p l := hup l; simp only [Pi.sub_apply]; omega)
    (fun l ↦ by
      have : p l ≤ w l := hpw l
      have := hwu l
      simp only [Pi.sub_apply]
      omega)
    (by simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib]; change sz p - sz u = 1; linarith)
  refine ⟨i, ?_, ?_⟩
  · have h1 := congrFun hi i
    have h2 : p i ≤ w i := hpw i
    simp only [Pi.sub_apply, Pi.single_eq_same] at h1
    omega
  · rw [← hi]
    abel

namespace IsKSimplex

variable {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ)
include h

/-- The size above the bottom point is injective on a Kuhn simplex. -/
lemma injOn_sz_sub_sz_lo : Set.InjOn (fun x ↦ sz x - sz h.lo) (σ : Set (Fin n → ℤ)) :=
  fun _ hx _ hy hxy ↦ h.eq_of_sz_eq hx hy (by simpa using hxy)

/-- The sizes above the bottom point of the points of a Kuhn simplex lie in `[0, d]`, where `d` is
the number of spread coordinates. -/
lemma image_sz_sub_sz_lo_subset :
    σ.image (fun x ↦ sz x - sz h.lo) ⊆
      Finset.Icc (0 : ℤ) (univ.filter fun i ↦ h.lo i < h.hi i).card := fun y hy ↦ by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have h1 := sz_le_sz (h.lo_le hx)
  have h2 := sz_le_sz (h.le_hi hx)
  have h3 := h.sz_hi_eq
  simp only [Finset.mem_Icc]
  constructor <;> linarith

/-- If a Kuhn simplex has as many points as spread coordinates, exactly one size strictly between
those of its ends is missing. -/
lemma exists_missing_sz (hc : σ.card = (univ.filter fun i ↦ h.lo i < h.hi i).card) :
    ∃ s : ℤ, 0 < s ∧ s < (univ.filter fun i ↦ h.lo i < h.hi i).card ∧
      (∀ x ∈ σ, sz x ≠ sz h.lo + s) ∧
      ∀ t : ℤ, 0 ≤ t → t ≤ (univ.filter fun i ↦ h.lo i < h.hi i).card → t ≠ s →
        ∃ x ∈ σ, sz x = sz h.lo + t := by
  set d := (univ.filter fun i ↦ h.lo i < h.hi i).card
  obtain ⟨s, hsnot, heq⟩ := Finset.exists_eq_insert_iff.2 ⟨h.image_sz_sub_sz_lo_subset,
    by rw [Finset.card_image_of_injOn h.injOn_sz_sub_sz_lo, hc]; simp [d]⟩
  have hmiss : ∀ x ∈ σ, sz x ≠ sz h.lo + s := fun x hx hxs ↦
    hsnot (Finset.mem_image.2 ⟨x, hx, by linarith⟩)
  have hsI : s ∈ Finset.Icc (0 : ℤ) d := heq ▸ Finset.mem_insert_self _ _
  rw [Finset.mem_Icc] at hsI
  have hs0 : s ≠ 0 := fun h0 ↦ hmiss _ h.lo_mem (by rw [h0, add_zero])
  have hsd : s ≠ d := fun h0 ↦ hmiss _ h.hi_mem (by rw [h.sz_hi_eq, h0])
  refine ⟨s, by omega, by omega, hmiss, fun t ht0 htd hts ↦ ?_⟩
  have ht : t ∈ insert s (σ.image fun x ↦ sz x - sz h.lo) := heq ▸ Finset.mem_Icc.2 ⟨ht0, htd⟩
  obtain ⟨x, hx, hxt⟩ := Finset.mem_image.1 ((Finset.mem_insert.1 ht).resolve_left hts)
  exact ⟨x, hx, by linarith⟩

/-- A new point of a Kuhn simplex that agrees with it on its constant coordinates lies above the
bottom point. -/
lemma lo_le_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hpσ : p ∉ σ)
    (hfix : ∀ i, h.hi i = h.lo i → p i = h.lo i) : h.lo ≤ p := by
  have hcomp := (h.insert_iff p).1 hp
  rcases (hcomp _ h.lo_mem).1 with hle | hge
  · refine absurd ?_ hpσ
    have : p = h.lo := funext fun i ↦ by
      rcases h.spread_cases i with hc | hc
      · exact hfix i hc
      · have h1 := ((hcomp _ h.hi_mem).2 i).2
        have h2 : p i ≤ h.lo i := hle i
        omega
    rw [this]
    exact h.lo_mem
  · exact hge

/-- A new point of a Kuhn simplex that agrees with it on its constant coordinates lies below the
top point. -/
lemma le_hi_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hpσ : p ∉ σ)
    (hfix : ∀ i, h.hi i = h.lo i → p i = h.lo i) : p ≤ h.hi := by
  have hcomp := (h.insert_iff p).1 hp
  rcases (hcomp _ h.hi_mem).1 with hle | hge
  · exact hle
  · refine absurd ?_ hpσ
    have : p = h.hi := funext fun i ↦ by
      rcases h.spread_cases i with hc | hc
      · rw [hc]
        exact hfix i hc
      · have h1 := ((hcomp _ h.lo_mem).2 i).1
        have h2 : h.hi i ≤ p i := hge i
        omega
    rw [this]
    exact h.hi_mem

/-- A new point between the ends of a Kuhn simplex has the size that the simplex misses: every
other size between the ends is taken by a point comparable with the new one. -/
lemma sz_eq_of_insert {p : Fin n → ℤ} (hp : IsKSimplex (insert p σ)) (hpσ : p ∉ σ)
    (hlo : h.lo ≤ p) (hhi : p ≤ h.hi) {s : ℤ}
    (himg : ∀ t : ℤ, 0 ≤ t → t ≤ (univ.filter fun i ↦ h.lo i < h.hi i).card → t ≠ s →
      ∃ x ∈ σ, sz x = sz h.lo + t) :
    sz p = sz h.lo + s := by
  have hcomp := (h.insert_iff p).1 hp
  by_contra hne
  have h1 := sz_le_sz hlo
  have h2 := sz_le_sz hhi
  have h3 := h.sz_hi_eq
  obtain ⟨x, hx, hxs⟩ := himg (sz p - sz h.lo) (by linarith) (by linarith)
    (fun h0 ↦ hne (by linarith))
  have hxs' : sz x = sz p := by linarith
  rcases (hcomp x hx).1 with h4 | h4
  · exact hpσ (by rw [eq_of_le_of_sz_eq h4 hxs'.symm]; exact hx)
  · exact hpσ (by rw [← eq_of_le_of_sz_eq h4 hxs']; exact hx)

/-- If a Kuhn simplex misses the size `S lo + s` and has points `u`, `w` of sizes `S lo + s ∓ 1`,
then adding to `u` a unit vector at a coordinate where `u < w` keeps a Kuhn simplex. -/
lemma isKSimplex_insert_add_single {u w : Fin n → ℤ} (hu : u ∈ σ) (hw : w ∈ σ) {s : ℤ}
    (hfu : sz u = sz h.lo + (s - 1)) (hfw : sz w = sz h.lo + (s + 1))
    (hmiss : ∀ x ∈ σ, sz x ≠ sz h.lo + s) {i : Fin n} (hi : u i < w i) :
    IsKSimplex (insert (u + Pi.single i 1) σ) := by
  have huw : u ≤ w := h.le_of_sz_le hu hw (by linarith)
  have hup := le_add_single u i
  have hpw := add_single_le huw hi
  rw [h.insert_iff]
  intro x hx
  refine ⟨?_, fun l ↦ ⟨?_, ?_⟩⟩
  · by_cases hxu : sz x ≤ sz u
    · exact Or.inr ((h.le_of_sz_le hx hu hxu).trans hup)
    · have hxs := hmiss x hx
      have : sz w ≤ sz x := by omega
      exact Or.inl (hpw.trans (h.le_of_sz_le hw hx this))
  · have h1 : (u + Pi.single i 1 : Fin n → ℤ) l ≤ w l := hpw l
    have h2 : w l ≤ h.hi l := h.le_hi hw l
    have h3 := h.hi_le_lo_add_one l
    have h4 : h.lo l ≤ x l := h.lo_le hx l
    omega
  · have h1 : u l ≤ (u + Pi.single i 1 : Fin n → ℤ) l := hup l
    have h2 : h.lo l ≤ u l := h.lo_le hu l
    have h3 := h.hi_le_lo_add_one l
    have h4 : x l ≤ h.hi l := h.le_hi hx l
    omega

/-- The points of a box containing `σ` agree with `σ` on the coordinates where `σ` is constant. -/
lemma eq_lo_of_mem_box {I : Finset (Fin n)} {a b z : Fin n → ℤ}
    (hB : ∀ x ∈ σ, x ∈ box I a b z) (hI : (univ.filter fun i ↦ h.lo i < h.hi i) = I)
    {p : Fin n → ℤ} (hp : p ∈ box I a b z) (i : Fin n) (hi : h.hi i = h.lo i) :
    p i = h.lo i := by
  have hiI : i ∉ I := fun hiI ↦ by
    have : i ∈ univ.filter fun i ↦ h.lo i < h.hi i := by rw [hI]; exact hiI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    omega
  rw [(mem_box.1 hp).2 i hiI, (mem_box.1 (hB _ h.lo_mem)).2 i hiI]

/-- If a Kuhn simplex misses only the size `S lo + s`, a new point making a Kuhn simplex with it
and agreeing with it on its constant coordinates lies between the points `u`, `w` of sizes
`S lo + s ∓ 1`, so it is `u + eᵢ` for a coordinate `i` with `u i < w i`. -/
lemma exists_eq_add_single_of_insert {p u w : Fin n → ℤ} (hps : IsKSimplex (insert p σ))
    (hpσ : p ∉ σ) (hfix : ∀ i, h.hi i = h.lo i → p i = h.lo i) {s : ℤ}
    (himg : ∀ t : ℤ, 0 ≤ t → t ≤ (univ.filter fun i ↦ h.lo i < h.hi i).card → t ≠ s →
      ∃ x ∈ σ, sz x = sz h.lo + t)
    (hu : u ∈ σ) (hw : w ∈ σ) (hfu : sz u = sz h.lo + (s - 1)) (hfw : sz w = sz h.lo + (s + 1))
    (hwu : ∀ i, w i ≤ u i + 1) :
    ∃ i, u i < w i ∧ p = u + Pi.single i 1 := by
  have hszp := h.sz_eq_of_insert hps hpσ (h.lo_le_of_insert hps hpσ hfix)
    (h.le_hi_of_insert hps hpσ hfix) himg
  have hcomp := (h.insert_iff p).1 hps
  have hup : u ≤ p := by
    rcases (hcomp u hu).1 with h3 | h3
    · have := sz_le_sz h3
      linarith
    · exact h3
  have hpw : p ≤ w := by
    rcases (hcomp w hw).1 with h3 | h3
    · exact h3
    · have := sz_le_sz h3
      linarith
  exact exists_eq_add_single hup hpw hwu (by linarith)

/-- Two points of a Kuhn simplex whose sizes differ by `k` differ in exactly `k` coordinates. -/
lemma card_filter_lt_eq_of_sz_eq {u w : Fin n → ℤ} (hu : u ∈ σ) (hw : w ∈ σ) {k : ℕ}
    (hs : sz w = sz u + k) : (univ.filter fun i ↦ u i < w i).card = k := by
  have := card_filter_lt_eq_sz_sub (h.le_of_sz_le hu hw (by omega)) (h.spread w hw u hu)
  omega

open Classical in
/-- **Full case** of the pseudomanifold lemma, described: if every coordinate of the box is
spread, the simplex misses only the size `S lo + s` and `u`, `w ∈ σ` have sizes `S lo + s ∓ 1`,
then the new points of the box are the points `u + eᵢ` with `u i < w i`. -/
lemma cofacets_full {I : Finset (Fin n)} {a b z : Fin n → ℤ}
    (hB : ∀ x ∈ σ, x ∈ box I a b z) (hI : (univ.filter fun i ↦ h.lo i < h.hi i) = I) {s : ℤ}
    (hmiss : ∀ x ∈ σ, sz x ≠ sz h.lo + s)
    (himg : ∀ t : ℤ, 0 ≤ t → t ≤ (univ.filter fun i ↦ h.lo i < h.hi i).card → t ≠ s →
      ∃ x ∈ σ, sz x = sz h.lo + t)
    {u w : Fin n → ℤ} (hu : u ∈ σ) (hw : w ∈ σ) (hfu : sz u = sz h.lo + (s - 1))
    (hfw : sz w = sz h.lo + (s + 1)) :
    ((box I a b z).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ)) =
      (univ.filter fun i ↦ u i < w i).image fun i ↦ u + Pi.single i 1 := by
  have huw : u ≤ w := h.le_of_sz_le hu hw (by linarith)
  ext p
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpB, hpσ, hps⟩
    obtain ⟨i, hi, rfl⟩ := h.exists_eq_add_single_of_insert hps hpσ
      (h.eq_lo_of_mem_box hB hI hpB) himg hu hw hfu hfw (h.spread w hw u hu)
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_box_of_le_of_le (hB u hu) (hB w hw) (le_add_single u i) (add_single_le huw hi),
      fun hmem ↦ hmiss _ hmem (by rw [sz_add_single]; linarith),
      h.isKSimplex_insert_add_single hu hw hfu hfw hmiss hi⟩

open Classical in
/-- **Full case** of the pseudomanifold lemma: every coordinate of the box is spread, one size is
missing, and the new points split the increment across the missing size. -/
lemma card_cofacets_full {I : Finset (Fin n)} {a b z : Fin n → ℤ}
    (hB : ∀ x ∈ σ, x ∈ box I a b z) (hI : (univ.filter fun i ↦ h.lo i < h.hi i) = I)
    (hk : σ.card = I.card) :
    ((box I a b z).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ)).card = 2 := by
  -- the missing size `S lo + s` and the points `u`, `w` of sizes `S lo + s ∓ 1`
  obtain ⟨s, hs0, hsk, hmiss, himg⟩ := h.exists_missing_sz (by rw [hI]; exact hk)
  rw [hI] at hsk
  obtain ⟨u, hu, hfu⟩ := himg (s - 1) (by omega) (by rw [hI]; omega) (by omega)
  obtain ⟨w, hw, hfw⟩ := himg (s + 1) (by omega) (by rw [hI]; omega) (by omega)
  -- the new points are `u + eᵢ` for the two coordinates `i` with `u i < w i`
  rw [h.cofacets_full hB hI hmiss himg hu hw hfu hfw,
    Finset.card_image_of_injective _ (add_single_injective u),
    h.card_filter_lt_eq_of_sz_eq hu hw (k := 2) (by rw [hfu, hfw]; push_cast; ring)]

end IsKSimplex

namespace IsKSimplex

variable {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ)
include h

/-- A coordinate is constant on a Kuhn simplex iff it takes that value at both ends. -/
lemma forall_apply_eq_iff (i : Fin n) (c : ℤ) :
    (∀ x ∈ σ, x i = c) ↔ h.lo i = c ∧ h.hi i = c := by
  refine ⟨fun hc ↦ ⟨hc _ h.lo_mem, hc _ h.hi_mem⟩, fun ⟨h1, h2⟩ x hx ↦ ?_⟩
  have h3 : h.lo i ≤ x i := h.lo_le hx i
  have h4 : x i ≤ h.hi i := h.le_hi hx i
  omega

/-- The spread coordinates of a Kuhn simplex in a box are box directions. -/
lemma spread_subset {I : Finset (Fin n)} {a b z : Fin n → ℤ} (hB : ∀ x ∈ σ, x ∈ box I a b z) :
    (univ.filter fun i ↦ h.lo i < h.hi i) ⊆ I := fun i hi ↦ by
  by_contra hiI
  have h1 := (mem_box.1 (hB _ h.lo_mem)).2 i hiI
  have h2 := (mem_box.1 (hB _ h.hi_mem)).2 i hiI
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

/-- If every box direction is spread, the simplex lies in no facet of the box. -/
lemma not_exists_const_of_spread_eq {I : Finset (Fin n)} {a b : Fin n → ℤ}
    (hI : (univ.filter fun i ↦ h.lo i < h.hi i) = I) :
    ¬ ∃ i ∈ I, (∀ x ∈ σ, x i = a i) ∨ (∀ x ∈ σ, x i = b i) := by
  rintro ⟨i, hi, hcst⟩
  have : i ∈ univ.filter fun i ↦ h.lo i < h.hi i := by rw [hI]; exact hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  rcases hcst with hcst | hcst <;>
  · obtain ⟨h1, h2⟩ := (h.forall_apply_eq_iff i _).1 hcst
    omega

/-- If all box directions but one are spread, the remaining direction `j` is constant on the
simplex. -/
lemma exists_flat_of_card {I : Finset (Fin n)} (hDI : (univ.filter fun i ↦ h.lo i < h.hi i) ⊆ I)
    (hc : (univ.filter fun i ↦ h.lo i < h.hi i).card + 1 = I.card) :
    ∃ j ∈ I, h.hi j = h.lo j ∧ ∀ i ∈ I, i ≠ j → h.lo i < h.hi i := by
  set D := univ.filter fun i ↦ h.lo i < h.hi i with hD
  have hsd : (I \ D).card = 1 := by rw [Finset.card_sdiff_of_subset hDI]; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hsd
  have hjmem : j ∈ I \ D := by rw [hj]; exact Finset.mem_singleton_self j
  have hjD := (Finset.mem_sdiff.1 hjmem).2
  simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hjD
  refine ⟨j, (Finset.mem_sdiff.1 hjmem).1, ?_, fun i hi hij ↦ ?_⟩
  · have : h.lo j ≤ h.hi j := h.lo_le h.hi_mem j
    omega
  · by_contra hc'
    have : i ∈ I \ D := Finset.mem_sdiff.2 ⟨hi, by
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc'⟩
    rw [hj, Finset.mem_singleton] at this
    exact hij this

/-- In the flat case, the simplex lies in a facet of the box iff its constant direction `j` sits at
an end of `[a j, b j]`. -/
lemma exists_const_iff_of_flat {I : Finset (Fin n)} {a b : Fin n → ℤ} {j : Fin n} (hjI : j ∈ I)
    (hj : h.hi j = h.lo j) (hD : ∀ i ∈ I, i ≠ j → h.lo i < h.hi i) :
    (∃ i ∈ I, (∀ x ∈ σ, x i = a i) ∨ (∀ x ∈ σ, x i = b i)) ↔ (h.lo j = a j ∨ h.lo j = b j) := by
  simp only [h.forall_apply_eq_iff]
  constructor
  · rintro ⟨i, hi, hcst⟩
    by_cases hij : i = j
    · subst hij
      exact hcst.imp And.left And.left
    · have := hD i hi hij
      rcases hcst with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro (h0 | h0)
    · exact ⟨j, hjI, Or.inl ⟨h0, hj.trans h0⟩⟩
    · exact ⟨j, hjI, Or.inr ⟨h0, hj.trans h0⟩⟩

open Classical in
/-- **Flat case**, counted: one extension when the constant direction `j` is at an end of
`[a j, b j]`, two otherwise. -/
lemma card_cofacets_flat {I : Finset (Fin n)} {a b z : Fin n → ℤ} (hab : ∀ i ∈ I, a i < b i)
    (hB : ∀ x ∈ σ, x ∈ box I a b z) {j : Fin n} (hjI : j ∈ I) (hj : h.hi j = h.lo j)
    (hD : ∀ i ∈ I, i ≠ j → h.lo i < h.hi i)
    (hc : σ.card = (univ.filter fun i ↦ h.lo i < h.hi i).card + 1) :
    ((box I a b z).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ)).card =
      if h.lo j = a j ∨ h.lo j = b j then 1 else 2 := by
  rw [h.cofacets_flat hB hD hj hc, Finset.filter_insert, Finset.filter_singleton]
  have hc₁ := sub_single_mem_box_iff (hB _ h.lo_mem) hjI
  have hc₂ := add_single_mem_box_iff (hB _ h.hi_mem) hjI
  have hne : h.lo - Pi.single j 1 ≠ h.hi + Pi.single j 1 := fun h0 ↦ by
    have := congrFun h0 j
    simp at this
    omega
  have habj := hab j hjI
  have hlo := (mem_box.1 (hB _ h.lo_mem)).1 j hjI
  by_cases ha : h.lo j = a j
  · rw [if_neg (by rw [hc₁]; omega), if_pos (by rw [hc₂]; omega), if_pos (Or.inl ha),
      Finset.card_singleton]
  · by_cases hb : h.lo j = b j
    · rw [if_pos (by rw [hc₁]; omega), if_neg (by rw [hc₂]; omega), if_pos (Or.inr hb),
        Finset.insert_empty, Finset.card_singleton]
    · rw [if_pos (by rw [hc₁]; omega), if_pos (by rw [hc₂]; omega),
        if_neg (fun h0 ↦ h0.elim ha hb), Finset.card_pair hne]

open Classical in
/-- **Pseudomanifold lemma.** In an integer box of dimension `k = #I` (coordinates in `I` range
over `[aᵢ, bᵢ]` with `aᵢ < bᵢ`, the others are fixed), a Kuhn simplex with `k` points has exactly
two extensions by one point of the box, and exactly one if it lies in a facet of the box. -/
theorem card_cofacets {I : Finset (Fin n)} {a b z : Fin n → ℤ} (hab : ∀ i ∈ I, a i < b i)
    (hB : ∀ x ∈ σ, x ∈ box I a b z) (hk : σ.card = I.card) :
    ((box I a b z).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ)).card =
      if ∃ i ∈ I, (∀ x ∈ σ, x i = a i) ∨ (∀ x ∈ σ, x i = b i) then 1 else 2 := by
  have hDI := h.spread_subset hB
  have hc1 := h.card_le
  have hc2 := Finset.card_le_card hDI
  rcases (by omega : (univ.filter fun i ↦ h.lo i < h.hi i).card = I.card ∨
      (univ.filter fun i ↦ h.lo i < h.hi i).card + 1 = I.card) with hc | hc
  · have hI := Finset.eq_of_subset_of_card_le hDI (by omega)
    rw [h.card_cofacets_full hB hI hk, if_neg (h.not_exists_const_of_spread_eq hI)]
  · obtain ⟨j, hjI, hj, hD⟩ := h.exists_flat_of_card hDI hc
    rw [h.card_cofacets_flat hab hB hjI hj hD (by omega)]
    exact if_congr (h.exists_const_iff_of_flat hjI hj hD).symm rfl rfl

end IsKSimplex

end Tucker
