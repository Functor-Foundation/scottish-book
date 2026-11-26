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
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local isometries of normed spaces

* `LocalIsometry.map_midpoint_of_image_midSet`: the set `midSet a b` of metric midpoints of two
  points of a real normed space determines their midpoint: it is the only point in all iterated
  central parts of `midSet a b` (the nested sets of the Mazur–Ulam theorem [MU32]). A map
  isometric on `midSet a b` and carrying it onto `midSet a' b'` sends the midpoint of `a, b` to
  that of `a', b'`.
* `LocalIsometry.eq_self_of_isometricOn`: a map isometric on `D ⊇ ball x₀ r` that is the identity on
  the ball fixes every point of `D` within `2r` of `x₀`; `LocalIsometry.eqOn_id_of_eqOn_id` spreads
  the identity from a small ball to a quarter of a larger one, by doubling the radius
  (`LocalIsometry.eqOn_id_ball_two_mul`, iterated in `LocalIsometry.eqOn_id_ball_mul_two_pow`) up to
  any ball inside `D` (`LocalIsometry.eqOn_id_ball_of_eqOn_id_ball`).
* `LocalIsometry.exists_linearIsometryEquiv_of_isometricOn_ball` (a weak local form of Mankiewicz's
  theorem [Ma72], proved directly): a map carrying `ball x₁ r` isometrically onto `ball (f x₁) r`
  agrees on `ball x₁ (r / 3)` with an affine isometry of `E` onto `F`. The linear part comes from
  `LocalIsometry.exists_linearIsometry_eq_of_norm_lt`: a map that is additive, norm-preserving and
  halves vectors on `ball 0 ρ` agrees there with a linear isometry, its `doublingExtension`
  `v ↦ 2ⁿ • φ (2⁻ⁿ • v)`. The proof recentres at `x₁`:
  `LocalIsometry.map_add_midpoint_sub_of_isometricOn_ball` (the recentred map preserves midpoints,
  by `LocalIsometry.map_midpoint_of_isometricOn_ball`, which carries metric midpoints onto
  metric midpoints with `LocalIsometry.midSet_subset_ball` and
  `LocalIsometry.IsometricOn.image_midSet_eq`),
  `LocalIsometry.exists_linearIsometry_eq_add_sub_of_isometricOn_ball` (it agrees with a linear
  isometry on `ball 0 (r / 3)`) and `LocalIsometry.surjective_of_eq_add_sub_of_isometricOn_ball`
  (that linear isometry is onto).
* `LocalIsometry.isometry_of_surjective_of_isometricOn` (Mori's theorem [Mo24]): a surjection from a
  separable Banach space onto a Banach space that is isometric on a ball around every point is an
  isometry. Its two steps are separate theorems:
  `LocalIsometry.exists_isometricOn_ball_image_eq_ball` (Lindelöf and Baire, in complete metric
  spaces: some ball is mapped isometrically onto a ball) and `LocalIsometry.eq_affine_of_eqOn_ball`
  (connectedness: agreement with a surjective affine isometry on one ball spreads to the whole
  space: the set of points near which the two maps agree is open,
  `LocalIsometry.isOpen_setOf_exists_eqOn_ball`, and closed,
  `LocalIsometry.isClosed_setOf_exists_eqOn_ball`, by `LocalIsometry.eqOn_of_eqOn_isometryEquiv`,
  which spreads agreement with an isometric bijection as `LocalIsometry.eqOn_id_of_eqOn_id` spreads
  the identity). The first step combines `LocalIsometry.exists_nonempty_interior_image_closedBall`
  (Lindelöf and Baire: if a surjection maps closed balls onto closed sets, one of the images has
  interior), `LocalIsometry.IsometricOn.isClosed_image` (isometric images of closed sets of a
  complete space are closed) and `LocalIsometry.IsometricOn.image_ball_eq_ball` (a ball around
  `h x` inside `h '' D` is the image of the ball around `x`).

Used for Problem 155 of the Scottish Book.

## References

* [MU32] S. Mazur, S. Ulam, C. R. Acad. Sci. Paris 194 (1932), 946–948.
* [Ma72] P. Mankiewicz, Bull. Acad. Polon. Sci. Sér. Sci. Math. Astronom. Phys. 20 (1972), 367–371.
* [Mo24] M. Mori, *On the Scottish Book Problem 155 by Mazur and Sternbach*, C. R. Math. Acad. Sci.
  Paris 362 (2024), 813–816, arXiv:2308.03339.
-/

@[expose] public section

open Metric Set

namespace LocalIsometry

section Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- `h` preserves distances between points of `S`. -/
def IsometricOn (h : X → Y) (S : Set X) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist (h x) (h y) = dist x y

lemma IsometricOn.mono {h : X → Y} {S T : Set X} (hh : IsometricOn h S) (hTS : T ⊆ S) :
    IsometricOn h T :=
  fun x hx y hy ↦ hh x (hTS hx) y (hTS hy)

lemma IsometricOn.diam_image {h : X → Y} {S : Set X} (hh : IsometricOn h S) :
    diam (h '' S) = diam S := by
  have hg : Isometry (fun x : S ↦ h x) := Isometry.of_dist_eq fun x y ↦ hh x x.2 y y.2
  have h1 : h '' S = range (fun x : S ↦ h x) := by ext; simp
  rw [h1, hg.diam_range, ← isometry_subtype_coe.diam_range, Subtype.range_coe]

lemma IsometricOn.isBounded_image {h : X → Y} {S : Set X} (hh : IsometricOn h S)
    (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (h '' S) := by
  rw [isBounded_iff] at hS ⊢
  obtain ⟨C, hC⟩ := hS
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hh x hx y hy]; exact hC hx hy

/-- The central part of `S`: points within half the diameter of every point of `S`. -/
def central (S : Set X) : Set X := {x | x ∈ S ∧ ∀ y ∈ S, dist x y ≤ diam S / 2}

lemma central_subset (S : Set X) : central S ⊆ S := fun _ h ↦ h.1

lemma diam_central_le (S : Set X) : diam (central S) ≤ diam S / 2 :=
  diam_le_of_forall_dist_le (by have := diam_nonneg (s := S); positivity)
    fun _ hx _ hy ↦ hx.2 _ hy.1

lemma IsometricOn.image_central {h : X → Y} {S : Set X} (hh : IsometricOn h S) :
    h '' central S = central (h '' S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hh x hxS z hz, hh.diam_image]
    exact hx z hz
  · rintro ⟨⟨x, hxS, rfl⟩, hy⟩
    refine ⟨x, ⟨hxS, fun z hz ↦ ?_⟩, rfl⟩
    have := hy (h z) ⟨z, hz, rfl⟩
    rwa [hh x hxS z hz, hh.diam_image] at this

lemma iterate_central_subset (S : Set X) (n : ℕ) : central^[n] S ⊆ S := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (central_subset _).trans ih

lemma IsometricOn.image_iterate_central {h : X → Y} {S : Set X} (hh : IsometricOn h S) (n : ℕ) :
    h '' central^[n] S = central^[n] (h '' S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      (hh.mono (iterate_central_subset S n)).image_central]

lemma diam_iterate_central_le (S : Set X) (n : ℕ) :
    diam (central^[n] S) ≤ diam S / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc diam (central (central^[n] S)) ≤ diam (central^[n] S) / 2 := diam_central_le _
      _ ≤ diam S / 2 ^ n / 2 := by gcongr
      _ = diam S / (2 ^ n * 2) := by rw [div_div]

/-- In a bounded set, at most one point lies in every iterated central part. -/
lemma eq_of_forall_mem_iterate_central {S : Set X} (hS : Bornology.IsBounded S) {p q : X}
    (hp : ∀ n, p ∈ central^[n] S) (hq : ∀ n, q ∈ central^[n] S) : p = q := by
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (diam S / ε) (by norm_num : (1 : ℝ) < 2)
  have h1 : dist p q ≤ diam S / 2 ^ n :=
    (dist_le_diam_of_mem (hS.subset (iterate_central_subset S n)) (hp n) (hq n)).trans
      (diam_iterate_central_le S n)
  have h2 : diam S / 2 ^ n ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    linarith
  linarith

/-- A map isometric on a closed subset `S` of a complete space has closed image. -/
lemma IsometricOn.isClosed_image [CompleteSpace X] {h : X → Y} {S : Set X} (hh : IsometricOn h S)
    (hS : IsClosed S) : IsClosed (h '' S) := by
  have : CompleteSpace S := hS.isComplete.completeSpace_coe
  have hg : Isometry (fun p : S ↦ h p) := Isometry.of_dist_eq fun p q ↦ hh p p.2 q q.2
  rw [image_eq_range]
  exact hg.isUniformInducing.isComplete_range.isClosed

/-- If `h` is isometric on `D ⊇ ball x r` and `ball (h x) r ⊆ h '' D`, then `h` maps `ball x r`
onto `ball (h x) r`. -/
lemma IsometricOn.image_ball_eq_ball {h : X → Y} {D : Set X} (hh : IsometricOn h D) {x : X}
    {r : ℝ} (hx : x ∈ D) (hD : ball x r ⊆ D) (hball : ball (h x) r ⊆ h '' D) :
    h '' ball x r = ball (h x) r := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ball, hh p (hD hp) x hx]; exact hp
  · obtain ⟨p, hp, rfl⟩ := hball hy
    rw [mem_ball, hh p hp x hx] at hy
    exact ⟨p, hy, rfl⟩

/-- **Lindelöf and Baire.** If a surjection from a separable space onto a complete metric space
maps every closed ball `closedBall x (ε x)` (with `ε x > 0`) onto a closed set, then one of these
images has nonempty interior. -/
lemma exists_nonempty_interior_image_closedBall [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [CompleteSpace Y] (U : X → Y) (hU : Function.Surjective U) {ε : X → ℝ} (hε : ∀ x, 0 < ε x)
    (hcl : ∀ x, IsClosed (U '' closedBall x (ε x))) :
    ∃ x, (interior (U '' closedBall x (ε x))).Nonempty := by
  have : Nonempty Y := Nonempty.map U ‹_›
  obtain ⟨T, hTc, hTcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x ↦ ball x (ε x)) (fun _ ↦ isOpen_ball)
  have hcov : ⋃ x : T, U '' closedBall (x : X) (ε x) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨p, rfl⟩ := hU y
    have : p ∈ ⋃ i ∈ T, ball i (ε i) := by
      rw [hTcover]; exact mem_iUnion.2 ⟨p, mem_ball_self (hε p)⟩
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 this
    exact mem_iUnion.2 ⟨⟨i, hi⟩, p, ball_subset_closedBall hp, rfl⟩
  have : Countable T := hTc.to_subtype
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed (fun x : T ↦ hcl x) hcov
  exact ⟨x, hx⟩

/-- **Step 1 of Mori's theorem (Baire).** A surjection from a separable complete metric space onto a
complete metric space that is isometric on a ball around every point maps some ball isometrically
onto a ball. -/
theorem exists_isometricOn_ball_image_eq_ball [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [CompleteSpace Y] (U : X → Y)
    (hU : Function.Surjective U) (hloc : ∀ x₀ : X, ∃ r > 0, IsometricOn U (ball x₀ r)) :
    ∃ x₁ : X, ∃ r > 0, IsometricOn U (ball x₁ r) ∧ U '' ball x₁ r = ball (U x₁) r := by
  choose ε hε hiso using hloc
  have hsubB : ∀ x : X, closedBall x (ε x / 2) ⊆ ball x (ε x) :=
    fun x ↦ closedBall_subset_ball (half_lt_self (hε x))
  obtain ⟨x, y₁, hy₁⟩ := exists_nonempty_interior_image_closedBall U hU (fun x ↦ half_pos (hε x))
    fun x ↦ ((hiso x).mono (hsubB x)).isClosed_image isClosed_closedBall
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 isOpen_interior y₁ hy₁
  obtain ⟨x₁, hx₁, rfl⟩ := interior_subset hy₁
  have hsub : ball x₁ (min ρ (ε x / 2)) ⊆ ball x (ε x) :=
    ball_subset_ball' (by linarith [min_le_right ρ (ε x / 2), mem_closedBall.1 hx₁])
  refine ⟨x₁, min ρ (ε x / 2), lt_min hρ (half_pos (hε x)), (hiso x).mono hsub,
    (hiso x).image_ball_eq_ball (hsubB x hx₁) hsub ?_⟩
  exact (ball_subset_ball (min_le_left _ _)).trans
    (hρsub.trans (interior_subset.trans (image_mono (hsubB x))))

/-- The set of points near which two maps agree is open. -/
lemma isOpen_setOf_exists_eqOn_ball {Z : Type*} (f g : X → Z) :
    IsOpen {z | ∃ δ > 0, EqOn f g (ball z δ)} := by
  refine Metric.isOpen_iff.2 fun z ⟨δ, hδ, hEq⟩ ↦ ⟨δ, hδ, fun w hw ↦ ?_⟩
  refine ⟨δ - dist w z, by rw [mem_ball] at hw; linarith, fun p hp ↦ hEq ?_⟩
  rw [mem_ball] at hp hw ⊢
  linarith [dist_triangle p w z]

end Metric

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The metric midpoints of `a` and `b`. -/
def midSet {X : Type*} [MetricSpace X] (a b : X) : Set X :=
  {p | dist p a = dist a b / 2 ∧ dist p b = dist a b / 2}

lemma midSet_subset_closedBall {X : Type*} [MetricSpace X] (a b : X) :
    midSet a b ⊆ closedBall a (dist a b / 2) := fun _ hp ↦ hp.1.le

lemma isBounded_midSet {X : Type*} [MetricSpace X] (a b : X) : Bornology.IsBounded (midSet a b) :=
  isBounded_closedBall.subset (midSet_subset_closedBall a b)

/-- The metric midpoints of `a` and `b` lie in `ball c R` once `dist a c + dist a b / 2 < R`. -/
lemma midSet_subset_ball {X : Type*} [MetricSpace X] {a b c : X} {R : ℝ}
    (h : dist a c + dist a b / 2 < R) : midSet a b ⊆ ball c R := fun p hp ↦ by
  rw [mem_ball]; linarith [dist_triangle p a c, hp.1]

/-- A map isometric on `D` carries the metric midpoints of `a, b ∈ D` onto those of `h a, h b`,
provided the former lie in `D` and the latter in `h '' D`. -/
lemma IsometricOn.image_midSet_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y] {h : X → Y}
    {D : Set X} (hh : IsometricOn h D) {a b : X} (ha : a ∈ D) (hb : b ∈ D)
    (hsub : midSet a b ⊆ D) (hsub' : midSet (h a) (h b) ⊆ h '' D) :
    h '' midSet a b = midSet (h a) (h b) := by
  have hab := hh a ha b hb
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hh p (hsub hp) a ha, hab]; exact hp.1
    · rw [hh p (hsub hp) b hb, hab]; exact hp.2
  · intro hq
    obtain ⟨p, hp, rfl⟩ := hsub' hq
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · rw [← hh p hp a ha, ← hab]; exact hq.1
    · rw [← hh p hp b hb, ← hab]; exact hq.2

lemma midpoint_mem_midSet (a b : E) : midpoint ℝ a b ∈ midSet a b := by
  refine ⟨?_, ?_⟩
  · rw [dist_midpoint_left]; simp; ring
  · rw [dist_midpoint_right]; simp; ring

omit [NormedSpace ℝ E] in
/-- Reflection through the midpoint. -/
lemma isometricOn_reflect (a b : E) (S : Set E) : IsometricOn (fun p ↦ a + b - p) S := by
  intro x _ y _
  rw [dist_eq_norm, dist_eq_norm, show a + b - x - (a + b - y) = -(x - y) by abel, norm_neg]

omit [NormedSpace ℝ E] in
lemma reflect_image_midSet (a b : E) : (fun p ↦ a + b - p) '' midSet a b = midSet a b := by
  have key : ∀ p ∈ midSet a b, a + b - p ∈ midSet a b := by
    rintro p ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, show a + b - p - a = -(p - b) by abel, norm_neg, ← dist_eq_norm, h2]
    · rw [dist_eq_norm, show a + b - p - b = -(p - a) by abel, norm_neg, ← dist_eq_norm, h1]
  refine subset_antisymm ?_ fun p hp ↦ ⟨a + b - p, key p hp, sub_sub_cancel _ _⟩
  rintro _ ⟨p, hp, rfl⟩; exact key p hp

lemma midpoint_mem_iterate_central (a b : E) (n : ℕ) :
    midpoint ℝ a b ∈ central^[n] (midSet a b) := by
  induction n with
  | zero => exact midpoint_mem_midSet a b
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih, fun y hy ↦ ?_⟩
    have hσ : a + b - y ∈ central^[n] (midSet a b) := by
      have := (isometricOn_reflect a b (midSet a b)).image_iterate_central n
      rw [reflect_image_midSet] at this
      rw [← this]; exact ⟨y, hy, rfl⟩
    have hm : midpoint ℝ a b = midpoint ℝ y (a + b - y) := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add]; congr 1; abel
    have hb : Bornology.IsBounded (central^[n] (midSet a b)) :=
      (isBounded_midSet a b).subset (iterate_central_subset _ n)
    have := dist_le_diam_of_mem hb hy hσ
    rw [hm, dist_comm, dist_left_midpoint]
    simp only [Real.norm_ofNat]
    linarith

/-- **Core.** A map that is isometric on the metric midpoints of `a, b` and carries them onto
the metric midpoints of `a', b'` sends the midpoint of `a, b` to the midpoint of `a', b'`. -/
theorem map_midpoint_of_image_midSet {f : E → F} {a b : E} {a' b' : F}
    (hf : IsometricOn f (midSet a b)) (himg : f '' midSet a b = midSet a' b') :
    f (midpoint ℝ a b) = midpoint ℝ a' b' := by
  refine eq_of_forall_mem_iterate_central (isBounded_midSet a' b') (fun n ↦ ?_)
    (midpoint_mem_iterate_central a' b')
  rw [← himg, ← hf.image_iterate_central n]
  exact ⟨_, midpoint_mem_iterate_central a b n, rfl⟩

lemma eq_of_midpoint_eq {a b c : E} (h : midpoint ℝ a b = midpoint ℝ a c) : b = c := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add] at h
  have h2 := congrArg (fun z ↦ (2 : ℝ) • z) h
  simp only [smul_smul] at h2
  norm_num at h2
  exact h2

/-- **Rigidity** ([Mo24], Lemma 1). If `g` is isometric on `D ⊇ ball x₀ r` and is the identity
on `ball x₀ r`, then it fixes every point of `D` within `2r` of `x₀`. -/
lemma eq_self_of_isometricOn {g : E → E} {D : Set E} {x₀ : E} {r : ℝ} (hg : IsometricOn g D)
    (hball : ball x₀ r ⊆ D) (hid : EqOn g id (ball x₀ r)) {x₁ : E} (hx₁ : x₁ ∈ D)
    (hd : dist x₁ x₀ < 2 * r) : g x₁ = x₁ := by
  have hr : 0 < r := by linarith [dist_nonneg (x := x₁) (y := x₀)]
  have hx₀D : x₀ ∈ D := hball (mem_ball_self hr)
  have hx₀ : g x₀ = x₀ := hid (mem_ball_self hr)
  have hdy : dist x₀ (g x₁) = dist x₀ x₁ := by
    have := hg x₀ hx₀D x₁ hx₁; rwa [hx₀] at this
  have hsmall : dist x₀ x₁ / 2 < r := by rw [dist_comm]; linarith
  -- distances from `x₁` and `g x₁` agree on the ball
  have hagree : ∀ p ∈ ball x₀ r, dist p (g x₁) = dist p x₁ := by
    intro p hp
    have := hg p (hball hp) x₁ hx₁
    rwa [show g p = p from hid hp] at this
  have hset : midSet x₀ x₁ = midSet x₀ (g x₁) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have hp : p ∈ ball x₀ r := by rw [mem_ball, h1]; exact hsmall
      exact ⟨by rw [h1, hdy], by rw [hagree p hp, h2, hdy]⟩
    · rintro ⟨h1, h2⟩
      have hp : p ∈ ball x₀ r := by rw [mem_ball, h1, hdy]; exact hsmall
      exact ⟨by rw [h1, hdy], by rw [← hagree p hp, h2, hdy]⟩
  have hiso : IsometricOn (id : E → E) (midSet x₀ x₁) := fun _ _ _ _ ↦ rfl
  have := map_midpoint_of_image_midSet (a' := x₀) (b' := g x₁) hiso (by rw [image_id, hset])
  exact (eq_of_midpoint_eq this).symm

/-- **Doubling.** If `g` is isometric on `D ⊇ ball q (2t)` and is the identity on `ball q t`, then
it is the identity on `ball q (2t)`. -/
lemma eqOn_id_ball_two_mul {g : E → E} {D : Set E} {q : E} {t : ℝ} (hg : IsometricOn g D)
    (hD : ball q (2 * t) ⊆ D) (hid : EqOn g id (ball q t)) : EqOn g id (ball q (2 * t)) := by
  intro x hx
  have ht : 0 ≤ t := by linarith [mem_ball.1 hx, dist_nonneg (x := x) (y := q)]
  exact eq_self_of_isometricOn hg ((ball_subset_ball (by linarith)).trans hD) hid (hD hx) hx

/-- **Iterated doubling.** If `g` is isometric on `D ⊇ ball q (t 2ⁿ)` and is the identity on
`ball q t`, then it is the identity on `ball q (t 2ⁿ)`. -/
lemma eqOn_id_ball_mul_two_pow {g : E → E} {D : Set E} {q : E} {t : ℝ} (hg : IsometricOn g D)
    (ht : 0 ≤ t) (hid : EqOn g id (ball q t)) (n : ℕ) (hD : ball q (t * 2 ^ n) ⊆ D) :
    EqOn g id (ball q (t * 2 ^ n)) := by
  induction n with
  | zero => simpa using hid
  | succ n ih =>
    rw [show t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) by ring] at hD ⊢
    have h0 : 0 ≤ t * 2 ^ n := by positivity
    exact eqOn_id_ball_two_mul hg hD (ih ((ball_subset_ball (by linarith)).trans hD))

/-- **Growing balls.** If `g` is isometric on `D ⊇ ball q R` and is the identity on some ball
`ball q s`, `s > 0`, then it is the identity on `ball q R`. -/
lemma eqOn_id_ball_of_eqOn_id_ball {g : E → E} {D : Set E} {q : E} {s R : ℝ}
    (hg : IsometricOn g D) (hD : ball q R ⊆ D) (hs : 0 < s) (hid : EqOn g id (ball q s)) :
    EqOn g id (ball q R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  set s' := min s R
  have hs' : 0 < s' := lt_min hs hR
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show 1 ≤ R / s' by
    rw [le_div_iff₀ hs', one_mul]; exact min_le_right _ _) (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hs'] at hn1
  rw [div_lt_iff₀ hs', pow_succ] at hn2
  have hsub : ball q (s' * 2 ^ n) ⊆ D := (ball_subset_ball (by linarith)).trans hD
  have h := eqOn_id_ball_mul_two_pow hg hs'.le (hid.mono (ball_subset_ball (min_le_left _ _)))
    n hsub
  exact fun x hx ↦ eq_self_of_isometricOn hg hsub h (hD hx) (by linarith [mem_ball.1 hx])

/-- **Spreading.** If `g` is isometric on `D ⊇ ball z ε` and is the identity on a ball around a
point `q` within `ε/4` of `z`, then it is the identity on `ball z (ε/4)`. -/
lemma eqOn_id_of_eqOn_id {g : E → E} {D : Set E} {z q : E} {ε s : ℝ} (hg : IsometricOn g D)
    (hD : ball z ε ⊆ D) (hq : dist q z < ε / 4) (hs : 0 < s) (hid : EqOn g id (ball q s)) :
    EqOn g id (ball z (ε / 4)) := by
  have hε : 0 < ε := by linarith [dist_nonneg (x := q) (y := z)]
  refine (eqOn_id_ball_of_eqOn_id_ball (R := ε / 2) hg ((ball_subset_ball' ?_).trans hD) hs
    hid).mono
    (ball_subset_ball' ?_) <;> linarith [dist_comm q z]

/-- **Spreading an isometry.** If `g` is isometric on `D ⊇ ball z ε` and agrees with an isometric
bijection `A : E ≃ᵢ Y` on a ball around a point `q` within `ε/4` of `z`, then it agrees with `A`
on `ball z (ε/4)`. -/
lemma eqOn_of_eqOn_isometryEquiv {Y : Type*} [MetricSpace Y] {g : E → Y} {D : Set E} {z q : E}
    {ε s : ℝ} (A : E ≃ᵢ Y) (hg : IsometricOn g D) (hD : ball z ε ⊆ D) (hq : dist q z < ε / 4)
    (hs : 0 < s) (hA : EqOn g A (ball q s)) : EqOn g A (ball z (ε / 4)) := by
  have hg' : IsometricOn (A.symm ∘ g) D := fun x hx y hy ↦ by
    rw [Function.comp_apply, Function.comp_apply, A.symm.dist_eq, hg x hx y hy]
  have hid : EqOn (A.symm ∘ g) id (ball q s) := fun x hx ↦ by simp [hA hx]
  intro x hx
  simpa using congrArg A (eqOn_id_of_eqOn_id hg' hD hq hs hid hx)

/-- On `ball x₁ (r/3)`, a map isometric on `ball x₁ r` and onto `ball (f x₁) r` preserves
midpoints. -/
lemma map_midpoint_of_isometricOn_ball {f : E → F} {x₁ : E} {r : ℝ}
    (hf : IsometricOn f (ball x₁ r)) (himg : f '' ball x₁ r = ball (f x₁) r) {a b : E}
    (ha : a ∈ ball x₁ (r / 3)) (hb : b ∈ ball x₁ (r / 3)) :
    f (midpoint ℝ a b) = midpoint ℝ (f a) (f b) := by
  have hr : 0 < r := by
    have := mem_ball.1 ha; linarith [dist_nonneg (x := a) (y := x₁)]
  rw [mem_ball] at ha hb
  have hab : dist a b < 2 * r / 3 := by linarith [dist_triangle_right a b x₁]
  have haB : a ∈ ball x₁ r := mem_ball.2 (by linarith)
  have hbB : b ∈ ball x₁ r := mem_ball.2 (by linarith)
  have hfa : dist (f a) (f x₁) = dist a x₁ := hf a haB x₁ (mem_ball_self hr)
  have hsub : midSet a b ⊆ ball x₁ r := midSet_subset_ball (by linarith)
  refine map_midpoint_of_image_midSet (hf.mono hsub) (hf.image_midSet_eq haB hbB hsub ?_)
  rw [himg]
  exact midSet_subset_ball (by rw [hfa, hf a haB b hbB]; linarith)

/-- A map with `φ 0 = 0` that preserves midpoints of points of norm `< ρ` halves vectors of norm
`< ρ`. -/
lemma map_half_smul_of_map_midpoint {φ : E → F} {ρ : ℝ} (hρ : 0 < ρ) (h0 : φ 0 = 0)
    (hmid : ∀ u v : E, ‖u‖ < ρ → ‖v‖ < ρ → φ (midpoint ℝ u v) = midpoint ℝ (φ u) (φ v))
    {v : E} (hv : ‖v‖ < ρ) : φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v := by
  have h := hmid 0 v (by simpa using hρ) hv
  rw [h0, midpoint_eq_smul_add, midpoint_eq_smul_add, zero_add, zero_add] at h
  simpa using h

/-- A map with `φ 0 = 0` that preserves midpoints of points of norm `< ρ` is additive on pairs
`u, v` with `u`, `v`, `u + v` of norm `< ρ`. -/
lemma map_add_of_map_midpoint {φ : E → F} {ρ : ℝ} (hρ : 0 < ρ) (h0 : φ 0 = 0)
    (hmid : ∀ u v : E, ‖u‖ < ρ → ‖v‖ < ρ → φ (midpoint ℝ u v) = midpoint ℝ (φ u) (φ v))
    {u v : E} (hu : ‖u‖ < ρ) (hv : ‖v‖ < ρ) (huv : ‖u + v‖ < ρ) : φ (u + v) = φ u + φ v := by
  have h1 := map_half_smul_of_map_midpoint hρ h0 hmid huv
  have h2 := hmid u v hu hv
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add] at h2
  have h3 : φ (u + v) = (2 : ℝ) • φ ((1 / 2 : ℝ) • (u + v)) := by
    rw [h1, smul_smul]; norm_num
  rw [h3, show (1 / 2 : ℝ) • (u + v) = (⅟2 : ℝ) • (u + v) by norm_num, h2, smul_smul]
  norm_num

lemma exists_lt_two_pow_mul {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : ∃ n : ℕ, t < 2 ^ n * ρ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / ρ) (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, by rwa [div_lt_iff₀ hρ] at hn⟩

lemma norm_inv_two_pow_smul_lt {v : E} {ρ : ℝ} {n : ℕ} (hn : ‖v‖ < 2 ^ n * ρ) :
    ‖((2 : ℝ) ^ n)⁻¹ • v‖ < ρ := by
  rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_lt_iff₀ (by positivity)]
  exact hn

/-- The doubling extension of `φ` from `ball 0 ρ`: `v ↦ 2ⁿ • φ (2⁻ⁿ • v)` for the least `n` with
`‖v‖ < 2ⁿ ρ` (and `0` if there is none, which happens only when `ρ ≤ 0`). -/
noncomputable def doublingExtension (φ : E → F) (ρ : ℝ) (v : E) : F := by
  classical
  exact if h : ∃ n : ℕ, ‖v‖ < 2 ^ n * ρ then
    ((2 : ℝ) ^ Nat.find h) • φ (((2 : ℝ) ^ Nat.find h)⁻¹ • v) else 0

section Doubling

variable {φ : E → F} {ρ : ℝ}

lemma two_pow_succ_smul_map_eq (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    {v : E} {n : ℕ} (hn : ‖v‖ < 2 ^ n * ρ) :
    ((2 : ℝ) ^ (n + 1)) • φ (((2 : ℝ) ^ (n + 1))⁻¹ • v) =
      ((2 : ℝ) ^ n) • φ (((2 : ℝ) ^ n)⁻¹ • v) := by
  have e : ((2 : ℝ) ^ (n + 1))⁻¹ • v = (1 / 2 : ℝ) • (((2 : ℝ) ^ n)⁻¹ • v) := by
    rw [smul_smul, pow_succ]; congr 1; field_simp
  rw [e, hhalf _ (norm_inv_two_pow_smul_lt hn), smul_smul, pow_succ]; congr 1; ring

lemma two_pow_smul_map_eq_of_le (hρ : 0 < ρ)
    (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    {v : E} {m n : ℕ} (hmn : m ≤ n) (hm : ‖v‖ < 2 ^ m * ρ) :
    ((2 : ℝ) ^ n) • φ (((2 : ℝ) ^ n)⁻¹ • v) = ((2 : ℝ) ^ m) • φ (((2 : ℝ) ^ m)⁻¹ • v) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hn : ‖v‖ < 2 ^ n * ρ := hm.trans_le (by gcongr; norm_num)
    rw [two_pow_succ_smul_map_eq hhalf hn, ih]

lemma doublingExtension_eq (hρ : 0 < ρ)
    (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    {v : E} {n : ℕ} (hn : ‖v‖ < 2 ^ n * ρ) :
    doublingExtension φ ρ v = ((2 : ℝ) ^ n) • φ (((2 : ℝ) ^ n)⁻¹ • v) := by
  classical
  have h : ∃ n : ℕ, ‖v‖ < 2 ^ n * ρ := ⟨n, hn⟩
  rw [doublingExtension, dif_pos h]
  exact (two_pow_smul_map_eq_of_le hρ hhalf (Nat.find_min' h hn) (Nat.find_spec h)).symm

lemma doublingExtension_of_norm_lt (hρ : 0 < ρ)
    (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    {v : E} (hv : ‖v‖ < ρ) : doublingExtension φ ρ v = φ v := by
  rw [doublingExtension_eq hρ hhalf (n := 0) (by simpa using hv)]
  simp

lemma norm_doublingExtension (hρ : 0 < ρ)
    (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    (hnorm : ∀ v : E, ‖v‖ < ρ → ‖φ v‖ = ‖v‖) (v : E) : ‖doublingExtension φ ρ v‖ = ‖v‖ := by
  obtain ⟨n, hn⟩ := exists_lt_two_pow_mul hρ ‖v‖
  rw [doublingExtension_eq hρ hhalf hn, norm_smul, hnorm _ (norm_inv_two_pow_smul_lt hn),
    norm_smul, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ (by positivity), norm_one, one_mul]

lemma doublingExtension_add (hρ : 0 < ρ)
    (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    (hadd : ∀ u v : E, ‖u‖ < ρ → ‖v‖ < ρ → ‖u + v‖ < ρ → φ (u + v) = φ u + φ v) (u v : E) :
    doublingExtension φ ρ (u + v) = doublingExtension φ ρ u + doublingExtension φ ρ v := by
  obtain ⟨n, hn⟩ := exists_lt_two_pow_mul hρ (‖u‖ + ‖v‖)
  have hu : ‖u‖ < 2 ^ n * ρ := by linarith [norm_nonneg v]
  have hv : ‖v‖ < 2 ^ n * ρ := by linarith [norm_nonneg u]
  have huv : ‖u + v‖ < 2 ^ n * ρ := (norm_add_le u v).trans_lt hn
  rw [doublingExtension_eq hρ hhalf huv, doublingExtension_eq hρ hhalf hu,
    doublingExtension_eq hρ hhalf hv, smul_add, hadd _ _ (norm_inv_two_pow_smul_lt hu)
      (norm_inv_two_pow_smul_lt hv) (by rw [← smul_add]; exact norm_inv_two_pow_smul_lt huv),
    smul_add]

/-- **Extension.** A map that is additive and norm-preserving on `ball 0 ρ` and halves vectors
there agrees on `ball 0 ρ` with a linear isometry of `E` into `F`. -/
theorem exists_linearIsometry_eq_of_norm_lt (hρ : 0 < ρ)
    (hhalf : ∀ v : E, ‖v‖ < ρ → φ ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • φ v)
    (hadd : ∀ u v : E, ‖u‖ < ρ → ‖v‖ < ρ → ‖u + v‖ < ρ → φ (u + v) = φ u + φ v)
    (hnorm : ∀ v : E, ‖v‖ < ρ → ‖φ v‖ = ‖v‖) :
    ∃ L : E →ₗᵢ[ℝ] F, ∀ v : E, ‖v‖ < ρ → L v = φ v := by
  let Lhom : E →+ F :=
    { toFun := doublingExtension φ ρ
      map_zero' := by rw [← norm_eq_zero, norm_doublingExtension hρ hhalf hnorm, norm_zero]
      map_add' := doublingExtension_add hρ hhalf hadd }
  have hcont : Continuous Lhom :=
    AddMonoidHomClass.continuous_of_bound Lhom 1 fun x ↦ by
      simp only [Lhom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul]
      exact (norm_doublingExtension hρ hhalf hnorm x).le
  exact ⟨{ (Lhom.toRealLinearMap hcont).toLinearMap with
      norm_map' := norm_doublingExtension hρ hhalf hnorm },
    fun v hv ↦ doublingExtension_of_norm_lt hρ hhalf hv⟩

end Doubling

/-- A linear map whose range contains a ball around `0` is surjective. -/
lemma surjective_of_ball_subset_range (L : E →ₗ[ℝ] F) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ball (0 : F) ρ ⊆ range L) : Function.Surjective L := by
  intro w
  obtain ⟨n, hn⟩ := exists_lt_two_pow_mul hρ ‖w‖
  obtain ⟨p, hp⟩ := h (mem_ball_zero_iff.2 (norm_inv_two_pow_smul_lt hn))
  exact ⟨(2 : ℝ) ^ n • p, by
    rw [map_smul, hp, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩

/-- Recentred at `x₁`, a map isometric on `ball x₁ r` and onto `ball (f x₁) r` preserves
midpoints of vectors of norm `< r / 3`. -/
lemma map_add_midpoint_sub_of_isometricOn_ball {f : E → F} {x₁ : E} {r : ℝ}
    (hf : IsometricOn f (ball x₁ r)) (himg : f '' ball x₁ r = ball (f x₁) r) {u v : E}
    (hu : ‖u‖ < r / 3) (hv : ‖v‖ < r / 3) :
    f (x₁ + midpoint ℝ u v) - f x₁ = midpoint ℝ (f (x₁ + u) - f x₁) (f (x₁ + v) - f x₁) := by
  have hmem : ∀ w : E, ‖w‖ < r / 3 → x₁ + w ∈ ball x₁ (r / 3) := by
    intro w hw; simpa [mem_ball, dist_eq_norm] using hw
  have h := map_midpoint_of_isometricOn_ball hf himg (hmem u hu) (hmem v hv)
  have e1 : midpoint ℝ (x₁ + u) (x₁ + v) = x₁ + midpoint ℝ u v := by
    simp only [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [e1] at h
  rw [h]; simp only [midpoint_eq_smul_add, invOf_eq_inv]; module

/-- Recentred at `x₁`, a map isometric on `ball x₁ r` and onto `ball (f x₁) r` agrees on vectors of
norm `< r / 3` with a linear isometry of `E` into `F`. -/
theorem exists_linearIsometry_eq_add_sub_of_isometricOn_ball {f : E → F} {x₁ : E} {r : ℝ}
    (hr : 0 < r) (hf : IsometricOn f (ball x₁ r)) (himg : f '' ball x₁ r = ball (f x₁) r) :
    ∃ L : E →ₗᵢ[ℝ] F, ∀ v : E, ‖v‖ < r / 3 → L v = f (x₁ + v) - f x₁ := by
  have hρ : 0 < r / 3 := by positivity
  have hφnorm : ∀ v : E, ‖v‖ < r / 3 → ‖f (x₁ + v) - f x₁‖ = ‖v‖ := by
    intro v hv
    have hv' : x₁ + v ∈ ball x₁ r := by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    simpa [dist_eq_norm] using hf (x₁ + v) hv' x₁ (mem_ball_self hr)
  have hmid := fun u v (hu : ‖u‖ < r / 3) (hv : ‖v‖ < r / 3) ↦
    map_add_midpoint_sub_of_isometricOn_ball hf himg hu hv
  have h0 : f (x₁ + 0) - f x₁ = 0 := by simp
  exact exists_linearIsometry_eq_of_norm_lt hρ
    (fun v hv ↦ map_half_smul_of_map_midpoint (φ := fun v ↦ f (x₁ + v) - f x₁) hρ h0 hmid hv)
    (fun u v hu hv huv ↦
      map_add_of_map_midpoint (φ := fun v ↦ f (x₁ + v) - f x₁) hρ h0 hmid hu hv huv) hφnorm

/-- A linear map that agrees on `ball 0 ρ`, `0 < ρ ≤ r`, with `v ↦ f (x₁ + v) - f x₁` for a map `f`
isometric on `ball x₁ r` and onto `ball (f x₁) r` is surjective. -/
lemma surjective_of_eq_add_sub_of_isometricOn_ball {f : E → F} {x₁ : E} {r ρ : ℝ}
    (L : E →ₗ[ℝ] F) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hf : IsometricOn f (ball x₁ r))
    (himg : f '' ball x₁ r = ball (f x₁) r) (hL : ∀ v : E, ‖v‖ < ρ → L v = f (x₁ + v) - f x₁) :
    Function.Surjective L := by
  refine surjective_of_ball_subset_range L hρ fun w hw ↦ ?_
  rw [mem_ball_zero_iff] at hw
  obtain ⟨p, hp, hfp⟩ : f x₁ + w ∈ f '' ball x₁ r := by
    rw [himg, mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw.trans_le hρr
  have hpx : ‖p - x₁‖ < ρ := by
    have := hf p hp x₁ (mem_ball_self (hρ.trans_le hρr))
    rw [hfp, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    rw [← this]; exact hw
  exact ⟨p - x₁, by rw [hL _ hpx, add_sub_cancel, hfp, add_sub_cancel_left]⟩

/-- **A weak local form of Mankiewicz's theorem** [Ma72]. A map isometric on `ball x₁ r` and
carrying it onto `ball (f x₁) r` agrees on `ball x₁ (r/3)` (not on the whole ball, as in
Mankiewicz's theorem) with an affine isometry of `E` onto `F`. -/
theorem exists_linearIsometryEquiv_of_isometricOn_ball {f : E → F} {x₁ : E} {r : ℝ}
    (hr : 0 < r) (hf : IsometricOn f (ball x₁ r)) (himg : f '' ball x₁ r = ball (f x₁) r) :
    ∃ L : E ≃ₗᵢ[ℝ] F, ∀ x ∈ ball x₁ (r / 3), f x = f x₁ + L (x - x₁) := by
  obtain ⟨L, hL⟩ := exists_linearIsometry_eq_add_sub_of_isometricOn_ball hr hf himg
  have hsurj : Function.Surjective L :=
    surjective_of_eq_add_sub_of_isometricOn_ball L.toLinearMap (by positivity) (by linarith) hf
      himg hL
  refine ⟨LinearIsometryEquiv.ofSurjective L hsurj, fun x hx ↦ ?_⟩
  have hxx : ‖x - x₁‖ < r / 3 := by rwa [mem_ball, dist_eq_norm] at hx
  change f x = f x₁ + L (x - x₁)
  rw [hL _ hxx, add_sub_cancel, add_sub_cancel]

/-- If `g` is isometric on a ball around every point, the set of points near which `g` agrees with
an isometric bijection `A : E ≃ᵢ Y` is closed. -/
lemma isClosed_setOf_exists_eqOn_ball {Y : Type*} [MetricSpace Y] {g : E → Y}
    (hloc : ∀ x₀ : E, ∃ r > 0, IsometricOn g (ball x₀ r)) (A : E ≃ᵢ Y) :
    IsClosed {z | ∃ δ > 0, EqOn g A (ball z δ)} := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  obtain ⟨ε, hε, hiso⟩ := hloc z
  obtain ⟨w, ⟨δ, hδ, hEq⟩, hwz⟩ := Metric.mem_closure_iff.1 hz (ε / 4) (by linarith)
  exact ⟨ε / 4, by linarith,
    eqOn_of_eqOn_isometryEquiv A hiso subset_rfl (by rwa [dist_comm]) hδ hEq⟩

/-- **Step 2 of Mori's theorem (connectedness).** A map from a real normed space onto a real normed
space that is isometric on a ball around every point and agrees with a surjective affine
isometry on some ball agrees with it everywhere. -/
theorem eq_affine_of_eqOn_ball (U : E → F) (hloc : ∀ x₀ : E, ∃ r > 0, IsometricOn U (ball x₀ r))
    (L : E ≃ₗᵢ[ℝ] F) {x₁ : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hL : ∀ x ∈ ball x₁ ρ, U x = U x₁ + L (x - x₁)) (z : E) :
    U z = U x₁ + L (z - x₁) := by
  let A : E ≃ᵢ F := ((IsometryEquiv.subRight x₁).trans L.toIsometryEquiv).trans
    (IsometryEquiv.addLeft (U x₁))
  have hA : ∀ z, A z = U x₁ + L (z - x₁) := fun z ↦ rfl
  -- the set of points near which `U` agrees with `A` is nonempty, open and closed
  have hS := IsClopen.eq_univ
    ⟨isClosed_setOf_exists_eqOn_ball hloc A, isOpen_setOf_exists_eqOn_ball U A⟩
    ⟨x₁, ρ, hρ, fun z hz ↦ (hL z hz).trans (hA z).symm⟩
  obtain ⟨δ, hδ, hEq⟩ : z ∈ {z | ∃ δ > 0, EqOn U A (ball z δ)} := hS ▸ mem_univ z
  exact (hEq (mem_ball_self hδ)).trans (hA z)

/-- **Mori's theorem** [Mo24]. A surjection from a separable Banach space onto a Banach space that
is isometric on a ball around every point is an isometry. -/
theorem isometry_of_surjective_of_isometricOn {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (U : X → Y) (hU : Function.Surjective U)
    (hloc : ∀ x₀ : X, ∃ r > 0, IsometricOn U (ball x₀ r)) : Isometry U := by
  obtain ⟨x₁, r, hr, hIr, himg⟩ := exists_isometricOn_ball_image_eq_ball U hU hloc
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_isometricOn_ball hr hIr himg
  have hUA := eq_affine_of_eqOn_ball U hloc L (by positivity : 0 < r / 3) hL
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [hUA a, hUA b]
  simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map,
    sub_sub_sub_cancel_right]

end Normed

end LocalIsometry
