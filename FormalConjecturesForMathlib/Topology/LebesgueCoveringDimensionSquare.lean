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

public import FormalConjecturesForMathlib.Topology.FixedPoint.BrouwerConvex
public import FormalConjecturesForMathlib.Topology.LebesgueCoveringDimension
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The unit square does not have covering dimension `≤ 1`

* `unitInterval.exists_eq_zero_of_square`: the **Poincaré–Miranda theorem** in dimension two, from
  Brouwer's fixed point theorem: a continuous `F : I × I → ℝ × ℝ` whose first coordinate is `≤ 0`
  on the left side and `≥ 0` on the right side, and whose second coordinate is `≤ 0` at the bottom
  and `≥ 0` at the top, has a zero.
* `unitInterval.exists_fixedPoint_square`: Brouwer's fixed point theorem on `I × I`, used for the
  Poincaré–Miranda theorem through the map clamping `p - F p` to the square.
* `unitInterval.not_hasLebesgueCoveringDimensionLE_square_one`: the unit square `I × I` does not
  have Lebesgue covering dimension at most `1` (the two-dimensional case of Lebesgue's covering
  theorem).

The proof of the second result: refine a cover by balls of radius `1/5` to a finite open cover `𝒱`
of order at most `2`. To each `V ∈ 𝒱` attach the vector `w V = (a V, b V)`, where `a V` is `-1` if
`V` meets the left side, `1` if it meets the right side, and `1/2` otherwise, and `b V` is `-1`,
`1` or `1/3` in the same way for the bottom and top sides. The map
`p ↦ ∑ V, infDist p Vᶜ • w V` satisfies the hypotheses of the Poincaré–Miranda theorem, but it
has no zero: a zero would be a positive combination of at most two of these vectors, for sets that
meet, and the values `1/2`, `1/3` are chosen so that no two admissible vectors point in opposite
directions.

In `unitInterval.CoveringDimensionSquare`: the two coordinates `vecFst`, `vecSnd` of `w V`, the
map `coverMap`, the Poincaré–Miranda conditions `exists_coverMap_eq_zero`, and the absence of a
zero `coverMap_ne_zero`, both for sets of diameter `< 2/5`. The last one reduces the sum to the
sets containing the point (`sum_filter_infDist_compl_mul`), whose weights are positive
(`infDist_compl_pos`); one set gives a nonzero first coordinate (`vecFst_ne_zero`), two sets give
vectors that do not cancel (`no_cancel_of_mem`).

The finite cover of order at most `2` by open sets of diameter `< 2/5` comes from
`HasLebesgueCoveringDimensionLE.exists_finset_dist_lt` (valid in every compact pseudometric
space), with the helpers `Metric.dist_lt_add_of_subset_ball` (a set inside a ball of radius `r`
has diameter `< 2r`) and `Set.Finite.card_filter_toFinset_le_of_encard_le` (from `Set.encard` to
`Finset.card`).
-/

@[expose] public section

open Set Metric

/-- Two points of a set contained in a ball of radius `r` are at distance less than `r + r`. -/
theorem Metric.dist_lt_add_of_subset_ball {X : Type*} [PseudoMetricSpace X] {V : Set X} {x : X}
    {r : ℝ} (hV : V ⊆ ball x r) {p q : X} (hp : p ∈ V) (hq : q ∈ V) : dist p q < r + r :=
  (dist_triangle_right p q x).trans_lt (add_lt_add (hV hp) (hV hq))

/-- For a finite set `s`, a bound on the extended cardinality of `{x ∈ s | P x}` bounds the number
of elements of `s.toFinset` satisfying `P`. -/
theorem Set.Finite.card_filter_toFinset_le_of_encard_le {α : Type*} {s : Set α} (hs : s.Finite)
    {P : α → Prop} [DecidablePred P] {n : ℕ} (h : {x ∈ s | P x}.encard ≤ n) :
    (hs.toFinset.filter P).card ≤ n := by
  have : {x ∈ s | P x} = ↑(hs.toFinset.filter P) := by ext; simp
  rw [this, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- A compact pseudometric space of covering dimension at most `n` has, for every `ε > 0`, a
finite open cover by sets of diameter less than `ε` in which every point lies in at most `n + 1`
members: refine a finite cover by balls of radius `ε / 2`. -/
theorem HasLebesgueCoveringDimensionLE.exists_finset_dist_lt {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {n : ℕ} (h : HasLebesgueCoveringDimensionLE X n) {ε : ℝ} (hε : 0 < ε)
    [∀ x : X, DecidablePred fun V : Set X ↦ x ∈ V] :
    ∃ s : Finset (Set X), (∀ V ∈ s, IsOpen V) ∧ (∀ x, ∃ V ∈ s, x ∈ V) ∧
      (∀ V ∈ s, ∀ p ∈ V, ∀ q ∈ V, dist p q < ε) ∧
      ∀ x, (s.filter fun V ↦ x ∈ V).card ≤ n + 1 := by
  obtain ⟨t, -, htf, htc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
  obtain ⟨𝒱, h𝒱f, h𝒱o, h𝒱c, h𝒱r, h𝒱d⟩ := h ((fun x ↦ ball x (ε / 2)) '' t) (htf.image _)
    (by rintro _ ⟨x, -, rfl⟩; exact isOpen_ball) (by rw [sUnion_image]; exact univ_subset_iff.1 htc)
  refine ⟨h𝒱f.toFinset, fun V hV ↦ h𝒱o V (h𝒱f.mem_toFinset.1 hV), fun x ↦ ?_,
    fun V hV p hp q hq ↦ ?_, fun x ↦ h𝒱f.card_filter_toFinset_le_of_encard_le (h𝒱d x)⟩
  · obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ 𝒱 := h𝒱c ▸ mem_univ x
    exact ⟨V, h𝒱f.mem_toFinset.2 hV, hxV⟩
  · obtain ⟨_, ⟨x, -, rfl⟩, hVU⟩ := h𝒱r V (h𝒱f.mem_toFinset.1 hV)
    exact (dist_lt_add_of_subset_ball hVU hp hq).trans_eq (add_halves ε)

namespace unitInterval

/-- **Brouwer's fixed point theorem** on the unit square `I × I`. -/
theorem exists_fixedPoint_square {G : I × I → I × I} (hG : Continuous G) :
    ∃ p, Function.IsFixedPt G p := by
  let P : ℝ × ℝ → I × I := fun q ↦ (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2)
  have hP : Continuous P :=
    (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((G (P q)).1, (G (P q)).2)
  have hg : Continuous g := ((continuous_subtype_val.comp (hG.comp hP).fst).prodMk
    (continuous_subtype_val.comp (hG.comp hP).snd))
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := Brouwer.exists_fixedPoint_of_isCompact_of_convex'
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 1).prod (convex_Icc 0 1)) hg.continuousOn
    fun q _ ↦ ⟨(G (P q)).1.2, (G (P q)).2.2⟩
  have hPq : P q = (⟨q.1, hq1⟩, ⟨q.2, hq2⟩) :=
    Prod.ext (projIcc_of_mem zero_le_one hq1) (projIcc_of_mem zero_le_one hq2)
  refine ⟨P q, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact (congrArg Prod.fst hq).trans (congrArg (fun p : I × I ↦ (p.1 : ℝ)) hPq).symm
  · exact (congrArg Prod.snd hq).trans (congrArg (fun p : I × I ↦ (p.2 : ℝ)) hPq).symm

/-- One coordinate of the Poincaré–Miranda argument: if clamping `t - s` to `[0, 1]` gives back
`t`, where `s ≤ 0` when `t = 0` and `0 ≤ s` when `t = 1`, then `s = 0`. -/
lemma eq_zero_of_projIcc_sub_eq {t : I} {s : ℝ} (h : projIcc 0 1 zero_le_one (t - s) = t)
    (h0 : t = 0 → s ≤ 0) (h1 : t = 1 → 0 ≤ s) : s = 0 := by
  have hct := congrArg Subtype.val h
  simp only [coe_projIcc] at hct
  rcases lt_or_ge ((t : ℝ) - s) 0 with hneg | hnn
  · have : t = 0 := Subtype.ext <| by
      rw [← hct]; simp [min_eq_right_of_lt (hneg.trans zero_lt_one), max_eq_left hneg.le]
    linarith [h0 this, t.2.1]
  rcases le_or_gt ((t : ℝ) - s) 1 with hle | hgt
  · rw [min_eq_right hle, max_eq_right hnn] at hct; linarith
  · have : t = 1 := Subtype.ext <| by rw [← hct, min_eq_left hgt.le, max_eq_right zero_le_one]; rfl
    linarith [h1 this, t.2.2]

/-- The **Poincaré–Miranda theorem** on the unit square. -/
theorem exists_eq_zero_of_square {F : I × I → ℝ × ℝ} (hF : Continuous F)
    (hl : ∀ y, (F (0, y)).1 ≤ 0) (hr : ∀ y, 0 ≤ (F (1, y)).1)
    (hb : ∀ x, (F (x, 0)).2 ≤ 0) (ht : ∀ x, 0 ≤ (F (x, 1)).2) : ∃ p, F p = 0 := by
  let G : I × I → I × I := fun p ↦
    (projIcc 0 1 zero_le_one (p.1 - (F p).1), projIcc 0 1 zero_le_one (p.2 - (F p).2))
  have hG : Continuous G :=
    (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).sub hF.fst)).prodMk
      (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).sub hF.snd))
  obtain ⟨⟨x, y⟩, hp⟩ := exists_fixedPoint_square hG
  refine ⟨(x, y), Prod.ext ?_ ?_⟩
  · refine eq_zero_of_projIcc_sub_eq (congrArg Prod.fst hp) (fun h ↦ ?_) (fun h ↦ ?_)
    · obtain rfl : x = 0 := h; exact hl y
    · obtain rfl : x = 1 := h; exact hr y
  · refine eq_zero_of_projIcc_sub_eq (congrArg Prod.snd hp) (fun h ↦ ?_) (fun h ↦ ?_)
    · obtain rfl : y = 0 := h; exact hb x
    · obtain rfl : y = 1 := h; exact ht x

/-- The arithmetic heart of the dimension argument: with `a`-values in `{-1, 1, 1/2}` and
`b`-values in `{-1, 1, 1/3}`, two positive multiples of admissible vectors `(a, b)` never cancel,
unless one `a` is `-1` and the other `1`. -/
lemma no_cancel {dV dW aV aW bV bW : ℝ} (hdV : 0 < dV) (hdW : 0 < dW)
    (haV : aV = -1 ∨ aV = 1 ∨ aV = 1 / 2) (haW : aW = -1 ∨ aW = 1 ∨ aW = 1 / 2)
    (hbV : bV = -1 ∨ bV = 1 ∨ bV = 1 / 3) (hbW : bW = -1 ∨ bW = 1 ∨ bW = 1 / 3)
    (hex : ¬ (aV = -1 ∧ aW = 1)) (hex' : ¬ (aV = 1 ∧ aW = -1))
    (h1 : dV * aV + dW * aW = 0) (h2 : dV * bV + dW * bW = 0) : False := by
  rcases haV with rfl | rfl | rfl <;> rcases haW with rfl | rfl | rfl <;>
    rcases hbV with rfl | rfl | rfl <;> rcases hbW with rfl | rfl | rfl <;>
    first | linarith | exact absurd ⟨rfl, rfl⟩ hex | exact absurd ⟨rfl, rfl⟩ hex'

lemma abs_fst_sub_le_dist (p q : I × I) : |(p.1 : ℝ) - q.1| ≤ dist p q := by
  simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_left _ _

lemma abs_snd_sub_le_dist (p q : I × I) : |(p.2 : ℝ) - q.2| ≤ dist p q := by
  simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]; exact le_max_right _ _

namespace CoveringDimensionSquare

/-! ### Sets of small diameter and the sides of the square -/

variable {V W : Set (I × I)}

/-- A set of diameter `< 2/5` is not the whole square. -/
lemma compl_nonempty (hV : ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5) : Vᶜ.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
  have := hV ((0, 0) : I × I) (hne ▸ mem_univ _) ((1, 1) : I × I) (hne ▸ mem_univ _)
  have h := abs_fst_sub_le_dist ((0, 0) : I × I) ((1, 1) : I × I)
  norm_num at h; linarith

/-- Two intersecting sets of diameter `< 2/5` cannot meet the left and the right side. -/
lemma not_left_right (hV : ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5)
    (hW : ∀ p ∈ W, ∀ q ∈ W, dist p q < 2 / 5) (hVW : (V ∩ W).Nonempty)
    (hL : ∃ p ∈ V, (p.1 : ℝ) = 0) (hR : ∃ q ∈ W, (q.1 : ℝ) = 1) : False := by
  obtain ⟨r, hrV, hrW⟩ := hVW
  obtain ⟨p, hp, hp0⟩ := hL
  obtain ⟨q, hq, hq1⟩ := hR
  have h1 := hV p hp r hrV
  have h2 := hW r hrW q hq
  have h3 := abs_fst_sub_le_dist p q
  have h4 := dist_triangle p r q
  rw [hp0, hq1] at h3; norm_num at h3; linarith

/-- A set of diameter `< 2/5` cannot meet the bottom and the top side. -/
lemma not_bottom_top (hV : ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5)
    (hB : ∃ p ∈ V, (p.2 : ℝ) = 0) (hT : ∃ q ∈ V, (q.2 : ℝ) = 1) : False := by
  obtain ⟨p, hp, hp0⟩ := hB
  obtain ⟨q, hq, hq1⟩ := hT
  have h1 := hV p hp q hq
  have h3 := abs_snd_sub_le_dist p q
  rw [hp0, hq1] at h3; norm_num at h3; linarith

/-! ### The vector attached to a set -/

open Classical in
/-- First coordinate of the vector attached to `V`: `-1` if `V` meets the left side, `1` if it
meets the right side, `1/2` otherwise. -/
noncomputable def vecFst (V : Set (I × I)) : ℝ :=
  if ∃ p ∈ V, (p.1 : ℝ) = 0 then -1 else if ∃ p ∈ V, (p.1 : ℝ) = 1 then 1 else 1 / 2

open Classical in
/-- Second coordinate of the vector attached to `V`: `-1` if `V` meets the bottom side, `1` if it
meets the top side, `1/3` otherwise. -/
noncomputable def vecSnd (V : Set (I × I)) : ℝ :=
  if ∃ p ∈ V, (p.2 : ℝ) = 0 then -1 else if ∃ p ∈ V, (p.2 : ℝ) = 1 then 1 else 1 / 3

lemma vecFst_mem (V : Set (I × I)) : vecFst V = -1 ∨ vecFst V = 1 ∨ vecFst V = 1 / 2 := by
  unfold vecFst; split_ifs <;> simp

lemma vecSnd_mem (V : Set (I × I)) : vecSnd V = -1 ∨ vecSnd V = 1 ∨ vecSnd V = 1 / 3 := by
  unfold vecSnd; split_ifs <;> simp

lemma vecFst_of_left {p : I × I} (hp : p ∈ V) (h : (p.1 : ℝ) = 0) : vecFst V = -1 := by
  unfold vecFst; rw [if_pos ⟨p, hp, h⟩]

lemma vecFst_of_right {p : I × I} (hp : p ∈ V) (h : (p.1 : ℝ) = 1)
    (hL : ¬ ∃ p ∈ V, (p.1 : ℝ) = 0) : vecFst V = 1 := by
  unfold vecFst; rw [if_neg hL, if_pos ⟨p, hp, h⟩]

lemma vecSnd_of_bottom {p : I × I} (hp : p ∈ V) (h : (p.2 : ℝ) = 0) : vecSnd V = -1 := by
  unfold vecSnd; rw [if_pos ⟨p, hp, h⟩]

lemma vecSnd_of_top {p : I × I} (hp : p ∈ V) (h : (p.2 : ℝ) = 1)
    (hB : ¬ ∃ p ∈ V, (p.2 : ℝ) = 0) : vecSnd V = 1 := by
  unfold vecSnd; rw [if_neg hB, if_pos ⟨p, hp, h⟩]

lemma exists_left_of_vecFst_eq_neg_one (h : vecFst V = -1) : ∃ p ∈ V, (p.1 : ℝ) = 0 := by
  unfold vecFst at h; split_ifs at h with h' <;> first | exact h' | norm_num at h

lemma exists_right_of_vecFst_eq_one (h : vecFst V = 1) : ∃ p ∈ V, (p.1 : ℝ) = 1 := by
  unfold vecFst at h; split_ifs at h with h' h'' <;> first | exact h'' | norm_num at h

/-! ### The map and its zero -/

/-- `p ↦ ∑ V ∈ s, infDist p Vᶜ • (vecFst V, vecSnd V)`. -/
noncomputable def coverMap (s : Finset (Set (I × I))) (p : I × I) : ℝ × ℝ :=
  (∑ V ∈ s, infDist p Vᶜ * vecFst V, ∑ V ∈ s, infDist p Vᶜ * vecSnd V)

lemma continuous_coverMap (s : Finset (Set (I × I))) : Continuous (coverMap s) :=
  (continuous_finsetSum _ fun _ _ ↦ (continuous_infDist_pt _).mul continuous_const).prodMk
    (continuous_finsetSum _ fun _ _ ↦ (continuous_infDist_pt _).mul continuous_const)

lemma infDist_compl_mul_nonpos {p : I × I} {c : ℝ} (h : p ∈ V → c = -1) :
    infDist p Vᶜ * c ≤ 0 := by
  by_cases hp : p ∈ V
  · rw [h hp, mul_neg_one, neg_nonpos]; exact infDist_nonneg
  · rw [infDist_zero_of_mem (show p ∈ Vᶜ from hp), zero_mul]

lemma infDist_compl_mul_nonneg {p : I × I} {c : ℝ} (h : p ∈ V → c = 1) :
    0 ≤ infDist p Vᶜ * c := by
  by_cases hp : p ∈ V
  · rw [h hp, mul_one]; exact infDist_nonneg
  · rw [infDist_zero_of_mem (show p ∈ Vᶜ from hp), zero_mul]

/-- For a finite family of sets of diameter `< 2/5`, `coverMap` satisfies the hypotheses of the
Poincaré–Miranda theorem, so it has a zero. -/
lemma exists_coverMap_eq_zero {s : Finset (Set (I × I))}
    (hs : ∀ V ∈ s, ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5) : ∃ p, coverMap s p = 0 :=
  exists_eq_zero_of_square (continuous_coverMap s)
    (fun _ ↦ Finset.sum_nonpos fun _ _ ↦ infDist_compl_mul_nonpos fun hp ↦ vecFst_of_left hp rfl)
    (fun _ ↦ Finset.sum_nonneg fun V hV ↦ infDist_compl_mul_nonneg fun hp ↦
      vecFst_of_right hp rfl fun hL ↦
        not_left_right (hs V hV) (hs V hV) ⟨_, hp, hp⟩ hL ⟨_, hp, rfl⟩)
    (fun _ ↦ Finset.sum_nonpos fun _ _ ↦ infDist_compl_mul_nonpos fun hp ↦
      vecSnd_of_bottom hp rfl)
    (fun _ ↦ Finset.sum_nonneg fun V hV ↦ infDist_compl_mul_nonneg fun hp ↦
      vecSnd_of_top hp rfl fun hB ↦ not_bottom_top (hs V hV) hB ⟨_, hp, rfl⟩)

/-- The first coordinate of the vector attached to a set is never zero. -/
lemma vecFst_ne_zero (V : Set (I × I)) : vecFst V ≠ 0 := by
  rcases vecFst_mem V with h | h | h <;> rw [h] <;> norm_num

/-- In a sum `∑ V ∈ s, infDist p Vᶜ * c V`, only the sets containing `p` contribute. -/
lemma sum_filter_infDist_compl_mul {X : Type*} [PseudoMetricSpace X] (s : Finset (Set X)) (p : X)
    [DecidablePred fun V : Set X ↦ p ∈ V] (c : Set X → ℝ) :
    ∑ V ∈ s.filter (fun V ↦ p ∈ V), infDist p Vᶜ * c V = ∑ V ∈ s, infDist p Vᶜ * c V := by
  rw [Finset.sum_filter_of_ne]
  intro V _ h
  by_contra hpV
  exact h (by rw [infDist_zero_of_mem (show p ∈ Vᶜ from hpV), zero_mul])

/-- A point of an open set of diameter `< 2/5` has positive distance to its complement. -/
lemma infDist_compl_pos (hV : ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5) (ho : IsOpen V) {p : I × I}
    (hp : p ∈ V) : 0 < infDist p Vᶜ :=
  (ho.isClosed_compl.notMem_iff_infDist_pos (compl_nonempty hV)).1 (by simpa using hp)

/-- Two distinct open sets of diameter `< 2/5` through a common point `p` contribute a nonzero
vector `infDist p Vᶜ • w V + infDist p Wᶜ • w W`. -/
lemma no_cancel_of_mem (hV : ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5)
    (hW : ∀ p ∈ W, ∀ q ∈ W, dist p q < 2 / 5) (hVo : IsOpen V) (hWo : IsOpen W) {p : I × I}
    (hpV : p ∈ V) (hpW : p ∈ W) (h1 : infDist p Vᶜ * vecFst V + infDist p Wᶜ * vecFst W = 0)
    (h2 : infDist p Vᶜ * vecSnd V + infDist p Wᶜ * vecSnd W = 0) : False :=
  no_cancel (infDist_compl_pos hV hVo hpV) (infDist_compl_pos hW hWo hpW) (vecFst_mem V)
    (vecFst_mem W) (vecSnd_mem V) (vecSnd_mem W)
    (fun ⟨h, h'⟩ ↦ not_left_right hV hW ⟨p, hpV, hpW⟩
      (exists_left_of_vecFst_eq_neg_one h) (exists_right_of_vecFst_eq_one h'))
    (fun ⟨h, h'⟩ ↦ not_left_right hW hV ⟨p, hpW, hpV⟩
      (exists_left_of_vecFst_eq_neg_one h') (exists_right_of_vecFst_eq_one h)) h1 h2

/-- For a finite family of open sets of diameter `< 2/5`, `coverMap` does not vanish at a point
that lies in one or two of them. -/
lemma coverMap_ne_zero {s : Finset (Set (I × I))}
    (hs : ∀ V ∈ s, ∀ p ∈ V, ∀ q ∈ V, dist p q < 2 / 5) (ho : ∀ V ∈ s, IsOpen V) {p : I × I}
    [DecidablePred fun V : Set (I × I) ↦ p ∈ V] (hp1 : ∃ V ∈ s, p ∈ V)
    (hp2 : (s.filter fun V ↦ p ∈ V).card ≤ 2) : coverMap s p ≠ 0 := by
  classical
  intro hp
  have h1 := (sum_filter_infDist_compl_mul s p vecFst).trans (congrArg Prod.fst hp)
  have h2 := (sum_filter_infDist_compl_mul s p vecSnd).trans (congrArg Prod.snd hp)
  set S := s.filter fun V ↦ p ∈ V
  obtain ⟨U, hUs, hpU⟩ := hp1
  have hU : U ∈ S := Finset.mem_filter.2 ⟨hUs, hpU⟩
  rcases Nat.lt_or_ge S.card 2 with hlt | hge
  · obtain ⟨V, hSV⟩ := Finset.card_eq_one.1
      (show S.card = 1 by have := Finset.card_pos.2 ⟨U, hU⟩; omega)
    obtain rfl : U = V := Finset.mem_singleton.1 (hSV ▸ hU)
    rw [hSV, Finset.sum_singleton] at h1
    exact vecFst_ne_zero U ((mul_eq_zero.1 h1).resolve_left (infDist_compl_pos (hs U hUs)
      (ho U hUs) hpU).ne')
  · obtain ⟨V, W, hVW, hSVW⟩ := Finset.card_eq_two.1 (le_antisymm hp2 hge)
    obtain ⟨hVs, hpV⟩ := Finset.mem_filter.1 (show V ∈ S by rw [hSVW]; simp)
    obtain ⟨hWs, hpW⟩ := Finset.mem_filter.1 (show W ∈ S by rw [hSVW]; simp)
    rw [hSVW, Finset.sum_pair hVW] at h1 h2
    exact no_cancel_of_mem (hs V hVs) (hs W hWs) (ho V hVs) (ho W hWs) hpV hpW h1 h2

end CoveringDimensionSquare

open CoveringDimensionSquare in
/-- **Lebesgue's covering theorem** for the square: the unit square does not have covering
dimension at most `1`. -/
theorem not_hasLebesgueCoveringDimensionLE_square_one :
    ¬ HasLebesgueCoveringDimensionLE (I × I) 1 := by
  classical
  intro hdim
  obtain ⟨s, hso, hsc, hs, hsd⟩ := hdim.exists_finset_dist_lt (by norm_num : (0 : ℝ) < 2 / 5)
  obtain ⟨p, hp⟩ := exists_coverMap_eq_zero hs
  exact coverMap_ne_zero hs hso (hsc p) (hsd p) hp

end unitInterval
