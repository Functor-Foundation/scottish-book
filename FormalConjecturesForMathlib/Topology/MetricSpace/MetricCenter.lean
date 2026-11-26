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

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Metric centers of pairs of points

For two points `p, q` of a metric space, Mazur (Scottish Book, Problem 69) considers the nested
sets `R₀ ⊇ R₁ ⊇ ⋯`: `R₀` is the metric segment `{x | d(p, x) + d(x, q) = d(p, q)}` and `Rₙ₊₁` is
the set of points of `Rₙ` at distance at most `diam Rₙ / 2` from every point of `Rₙ` (the
"central part" of `Rₙ`, as in the proof of the Mazur–Ulam theorem). A point `c` is the *metric
center* of `(p, q)` if `⋂ₙ Rₙ = {c}`.

## Main definitions

* `Metric.centerSets p q n`: the set `Rₙ`.
* `Metric.IsMetricCenter p q c`: `⋂ₙ Rₙ = {c}`.

## Main results

* `Metric.diam_centerSets_le`: `diam Rₙ ≤ d(p, q) / 2ⁿ`, so `⋂ₙ Rₙ` has at most one point
  (`Metric.subsingleton_iInter_centerSets`) and a metric center is unique when it exists.
* `IsometryEquiv.centerSets_image`, `IsometryEquiv.isMetricCenter_image`: isometries carry the sets
  `Rₙ` and metric centers, since they carry metric segments
  (`IsometryEquiv.image_setOf_dist_add_dist_eq`) and central parts of sets
  (`IsometryEquiv.image_setOf_forall_dist_le`).
* `Metric.isMetricCenter_iff_eq_midpoint`: in a real normed space the metric center of `(a, b)`
  always exists and is the midpoint (`Metric.midpoint_mem_centerSets`, from the symmetry of the
  sets `Rₙ` about the midpoint, `Metric.add_sub_mem_centerSets`, the case `n = 0`,
  `Metric.midpoint_mem_centerSets_zero`, and `Metric.dist_midpoint_le_diam_div_two`: a bounded
  set containing the reflection of `x` through a point lies within half its diameter of it from
  `x`); hence `Metric.existsUnique_isMetricCenter_right`: for all `p, q` exactly one `x` has `q`
  as the metric center of `(p, x)`. These are conditions (1) and (2) of Problem 69 for normed
  spaces.
-/

@[expose] public section

open Set Filter Topology

namespace Metric

variable {E : Type*} [MetricSpace E]

/-- The sets `R₀ ⊇ R₁ ⊇ ⋯`: `R₀` is the metric segment between `p` and `q`, and `Rₙ₊₁` consists of
the points of `Rₙ` at distance at most half the diameter of `Rₙ` from every point of `Rₙ`. -/
noncomputable def centerSets (p q : E) : ℕ → Set E
  | 0 => {x | dist p x + dist x q = dist p q}
  | n + 1 => {r | r ∈ centerSets p q n ∧
      ∀ x ∈ centerSets p q n, dist r x ≤ Metric.diam (centerSets p q n) / 2}

/-- `c` is the metric center of the pair `(p, q)`: the intersection of all `centerSets p q n`
is `{c}`. -/
def IsMetricCenter (p q c : E) : Prop := ⋂ n, centerSets p q n = {c}

theorem centerSets_zero (p q : E) :
    centerSets p q 0 = {x | dist p x + dist x q = dist p q} := rfl

theorem centerSets_succ (p q : E) (n : ℕ) :
    centerSets p q (n + 1) = {r | r ∈ centerSets p q n ∧
      ∀ x ∈ centerSets p q n, dist r x ≤ diam (centerSets p q n) / 2} := rfl

theorem centerSets_succ_subset (p q : E) (n : ℕ) :
    centerSets p q (n + 1) ⊆ centerSets p q n := fun _ h ↦ h.1

theorem centerSets_antitone (p q : E) : Antitone (centerSets p q) :=
  antitone_nat_of_succ_le (centerSets_succ_subset p q)

theorem left_mem_centerSets_zero (p q : E) : p ∈ centerSets p q 0 := by
  simp [centerSets_zero]

theorem right_mem_centerSets_zero (p q : E) : q ∈ centerSets p q 0 := by
  simp [centerSets_zero]

theorem centerSets_comm (p q : E) (n : ℕ) : centerSets p q n = centerSets q p n := by
  induction n with
  | zero =>
    ext x
    simp only [centerSets_zero, mem_ofPred_eq]
    rw [dist_comm p q, add_comm, dist_comm p x, dist_comm x q]
  | succ n ih => simp only [centerSets_succ, ih]

theorem isMetricCenter_comm {p q c : E} : IsMetricCenter p q c ↔ IsMetricCenter q p c := by
  simp only [IsMetricCenter, centerSets_comm p q]

/-- The metric segment between `p` and `q` has diameter at most `d(p, q)`. -/
theorem diam_centerSets_zero_le (p q : E) : diam (centerSets p q 0) ≤ dist p q := by
  refine diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
  simp only [centerSets_zero, mem_ofPred_eq] at hx hy
  have h1 := dist_triangle x p y
  have h2 := dist_triangle x q y
  rw [dist_comm x p] at h1
  rw [dist_comm q y] at h2
  linarith [min_le_left (dist x y) (dist x y)]

theorem isBounded_centerSets (p q : E) (n : ℕ) : Bornology.IsBounded (centerSets p q n) := by
  refine (isBounded_closedBall (x := p) (r := dist p q)).subset ?_
  intro x hx
  have hx0 : x ∈ centerSets p q 0 := centerSets_antitone p q (Nat.zero_le n) hx
  simp only [centerSets_zero, mem_ofPred_eq] at hx0
  rw [mem_closedBall, dist_comm]
  linarith [dist_nonneg (x := x) (y := q)]

theorem diam_centerSets_succ_le (p q : E) (n : ℕ) :
    diam (centerSets p q (n + 1)) ≤ diam (centerSets p q n) / 2 :=
  diam_le_of_forall_dist_le (div_nonneg diam_nonneg zero_le_two) fun _ hx _ hy ↦ hx.2 _ hy.1

/-- The diameters of the sets `centerSets p q n` decrease at least geometrically. -/
theorem diam_centerSets_le (p q : E) (n : ℕ) :
    diam (centerSets p q n) ≤ dist p q / 2 ^ n := by
  induction n with
  | zero => simpa using diam_centerSets_zero_le p q
  | succ n ih =>
    refine (diam_centerSets_succ_le p q n).trans ?_
    rw [pow_succ, ← div_div]
    linarith

/-- The intersection of the sets `centerSets p q n` has at most one point. -/
theorem subsingleton_iInter_centerSets (p q : E) : (⋂ n, centerSets p q n).Subsingleton := by
  intro x hx y hy
  rw [mem_iInter] at hx hy
  have hle : ∀ n : ℕ, dist x y ≤ dist p q * (1 / 2) ^ n := fun n ↦ by
    rw [one_div_pow, ← div_eq_mul_one_div]
    exact (dist_le_diam_of_mem (isBounded_centerSets p q n) (hx n) (hy n)).trans
      (diam_centerSets_le p q n)
  have ht : Tendsto (fun n : ℕ ↦ dist p q * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (dist p q)
  exact dist_le_zero.1 (ge_of_tendsto' ht hle)

/-- A point of all the sets `centerSets p q n` is the metric center of `(p, q)`. -/
theorem isMetricCenter_iff_forall_mem {p q c : E} :
    IsMetricCenter p q c ↔ ∀ n, c ∈ centerSets p q n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · have : c ∈ ⋂ n, centerSets p q n := by rw [h]; exact mem_singleton c
    exact mem_iInter.1 this n
  · exact (subsingleton_iInter_centerSets p q).eq_singleton_of_mem (mem_iInter.2 h)

theorem IsMetricCenter.unique {p q c c' : E} (h : IsMetricCenter p q c)
    (h' : IsMetricCenter p q c') : c = c' := by
  have := h.symm.trans h'
  exact singleton_eq_singleton_iff.1 this

/-- The metric center lies on the metric segment. -/
theorem IsMetricCenter.dist_add_dist {p q c : E} (h : IsMetricCenter p q c) :
    dist p c + dist c q = dist p q :=
  isMetricCenter_iff_forall_mem.1 h 0

end Metric

open Metric

namespace IsometryEquiv

variable {E E' : Type*} [MetricSpace E] [MetricSpace E']

/-- An isometry carries the metric segment between `p` and `q` onto the metric segment between
`φ p` and `φ q`. -/
theorem image_setOf_dist_add_dist_eq (φ : E ≃ᵢ E') (p q : E) :
    φ '' {x | dist p x + dist x q = dist p q} =
      {y | dist (φ p) y + dist y (φ q) = dist (φ p) (φ q)} := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  simp only [φ.injective.mem_set_image, mem_ofPred_eq, φ.dist_eq]

/-- An isometry carries the set of points of `s` within distance `r` of every point of `s` onto
the corresponding set for `φ '' s`. -/
theorem image_setOf_forall_dist_le (φ : E ≃ᵢ E') (s : Set E) (r : ℝ) :
    φ '' {x | x ∈ s ∧ ∀ y ∈ s, dist x y ≤ r} =
      {x | x ∈ φ '' s ∧ ∀ y ∈ φ '' s, dist x y ≤ r} := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  simp only [φ.injective.mem_set_image, mem_ofPred_eq, forall_mem_image, φ.dist_eq]

/-- An isometry carries the sets `centerSets p q n` onto `centerSets (φ p) (φ q) n`. -/
theorem centerSets_image (φ : E ≃ᵢ E') (p q : E) (n : ℕ) :
    centerSets (φ p) (φ q) n = φ '' centerSets p q n := by
  induction n with
  | zero => exact (φ.image_setOf_dist_add_dist_eq p q).symm
  | succ n ih =>
    rw [centerSets_succ, centerSets_succ, ih, φ.isometry.diam_image,
      φ.image_setOf_forall_dist_le]

/-- An isometry carries metric centers to metric centers. -/
theorem isMetricCenter_image (φ : E ≃ᵢ E') {p q c : E} :
    IsMetricCenter (φ p) (φ q) (φ c) ↔ IsMetricCenter p q c := by
  simp only [IsMetricCenter, centerSets_image]
  rw [← image_iInter φ.bijective, ← image_singleton]
  exact (image_injective.2 φ.injective).eq_iff

end IsometryEquiv

namespace Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- In a normed group the sets `centerSets a b n` are symmetric about the midpoint of `a, b`: they
are invariant under the reflection `x ↦ a + b - x`. -/
theorem add_sub_mem_centerSets {a b x : F} {n : ℕ} (hx : x ∈ centerSets a b n) :
    a + b - x ∈ centerSets a b n := by
  -- the reflection through the midpoint
  let σ : F ≃ᵢ F := (IsometryEquiv.neg F).trans (IsometryEquiv.addLeft (a + b))
  have hσ : ∀ x, σ x = a + b - x := fun x ↦ by simp [σ, sub_eq_add_neg]
  have h := σ.centerSets_image a b n
  rw [hσ, hσ, add_sub_cancel_left, add_sub_cancel_right, centerSets_comm] at h
  rw [← hσ, h]
  exact mem_image_of_mem σ hx

/-- In a real normed space the midpoint of `a, b` lies on the metric segment between them. -/
theorem midpoint_mem_centerSets_zero (a b : F) : midpoint ℝ a b ∈ centerSets a b 0 := by
  simp only [centerSets_zero, mem_ofPred_eq, dist_left_midpoint, dist_midpoint_right]
  simp; ring

/-- If a bounded set `s` in a real normed space contains `x` together with its reflection
`a + b - x` through the midpoint of `a, b`, then this midpoint is at distance at most `diam s / 2`
from `x`. -/
theorem dist_midpoint_le_diam_div_two {s : Set F} (hs : Bornology.IsBounded s) {a b x : F}
    (hx : x ∈ s) (hx' : a + b - x ∈ s) : dist (midpoint ℝ a b) x ≤ diam s / 2 := by
  have hmid : midpoint ℝ a b = midpoint ℝ x (a + b - x) := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add]; congr 1; abel
  have := dist_le_diam_of_mem hs hx hx'
  rw [hmid, dist_comm, dist_left_midpoint]
  simp only [Real.norm_ofNat]
  linarith

/-- In a real normed space, the midpoint of `a, b` lies in every set `centerSets a b n`, and these
sets are symmetric about it. -/
theorem midpoint_mem_centerSets (a b : F) (n : ℕ) :
    midpoint ℝ a b ∈ centerSets a b n ∧
      ∀ x ∈ centerSets a b n, a + b - x ∈ centerSets a b n := by
  refine ⟨?_, fun x hx ↦ add_sub_mem_centerSets hx⟩
  induction n with
  | zero => exact midpoint_mem_centerSets_zero a b
  | succ n ih =>
    exact ⟨ih, fun x hx ↦ dist_midpoint_le_diam_div_two (isBounded_centerSets a b n) hx
      (add_sub_mem_centerSets hx)⟩

/-- In a real normed space the midpoint is the metric center. -/
theorem isMetricCenter_midpoint (a b : F) : IsMetricCenter a b (midpoint ℝ a b) :=
  isMetricCenter_iff_forall_mem.2 fun n ↦ (midpoint_mem_centerSets a b n).1

theorem isMetricCenter_iff_eq_midpoint {a b c : F} :
    IsMetricCenter a b c ↔ c = midpoint ℝ a b :=
  ⟨fun h ↦ h.unique (isMetricCenter_midpoint a b), fun h ↦ h ▸ isMetricCenter_midpoint a b⟩

theorem IsMetricCenter.eq_midpoint {a b c : F} (h : IsMetricCenter a b c) :
    c = midpoint ℝ a b :=
  isMetricCenter_iff_eq_midpoint.1 h

/-- Condition (1) of Scottish Book Problem 69 in a normed space: every pair has exactly one metric
center. -/
theorem existsUnique_isMetricCenter (a b : F) : ∃! c, IsMetricCenter a b c :=
  ⟨midpoint ℝ a b, isMetricCenter_midpoint a b, fun _ h ↦ h.eq_midpoint⟩

/-- Condition (2) of Scottish Book Problem 69 in a normed space: for all `p, q` exactly one `x`
has `q` as the metric center of `(p, x)`, namely the reflection of `p` in `q`. -/
theorem existsUnique_isMetricCenter_right (p q : F) : ∃! x, IsMetricCenter p x q := by
  simp only [isMetricCenter_iff_eq_midpoint, eq_comm (a := q), midpoint_eq_iff]
  exact ⟨_, rfl, fun _ h ↦ h.symm⟩

end Metric
