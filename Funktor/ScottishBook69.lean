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
import FormalConjectures.ScottishBook.«69»
import FormalConjecturesForMathlib.Topology.MetricSpace.MetricCenter

/-!
# Scottish Book Problem 69: the hyperbolic plane

Proof of `ScottishBook69.scottish_book_69` (Mazur's negative answer; the counterexample of the
2015 commentary, Lobachevsky geometry) with our own proof that the hyperbolic plane `ℍ`
(Mathlib's `UpperHalfPlane`, complete because proper) is a counterexample.

* The sets `centerSets` and metric centers come from the library
  (`FormalConjecturesForMathlib/Topology/MetricSpace/MetricCenter`), whose definitions agree with
  those of the statement by `rfl`; isometries carry them (`IsometryEquiv.isMetricCenter_image`).
* On the vertical line `v t = i eᵗ`: `d(v 0, z) + d(z, v L) = L` only for `z = v t`, `t ∈ [0, L]`
  (`dist_log_im_le` and the equality case of the formula for `cosh d`), so the center of
  `(v 0, v L)` is `v (L/2)`.
* `SL(2, ℝ)` moves any pair `(p, q)` to `(v 0, v (d p q))` (`toSL2R`, a rotation about `i` chosen by
  the intermediate value theorem, and `z ↦ -1/z`), which gives unique centers and, with a short
  computation on `cosh`, unique extensions.
* In a normed space the metric center is the midpoint (library, `IsMetricCenter.eq_midpoint`).
  If `ℍ` were isometric to a normed space, two chains of point reflections in `i`, `2i`, `1 + i`
  would end at the same point; in `ℍ` they end at `6 + 2i` and `(33 + 4i)/17`.
  Each step is a center checked from rational values of `cosh` of distances.
-/

open Metric Set UpperHalfPlane Real
open scoped MatrixGroups

namespace Funktor.ScottishBook69

/- ### Bridge to the statement -/

lemma statement_centerSets_eq {E : Type*} [MetricSpace E] (p q : E) :
    ScottishBook69.centerSets p q = centerSets p q := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ScottishBook69.centerSets, centerSets_succ, ih]

lemma statement_isMetricCenter_iff {E : Type*} [MetricSpace E] {p q c : E} :
    ScottishBook69.IsMetricCenter p q c ↔ IsMetricCenter p q c := by
  simp only [ScottishBook69.IsMetricCenter, IsMetricCenter, statement_centerSets_eq]

/- ### The vertical line -/

/-- The point `i eᵗ`. -/
noncomputable def v : ℝ → ℍ := fun t ↦ mk ⟨0, exp t⟩ (exp_pos t)

lemma isometry_v : Isometry v := isometry_vertical_line 0

lemma v_re (t : ℝ) : (v t).re = 0 := rfl
lemma v_im (t : ℝ) : (v t).im = exp t := rfl

lemma dist_v (a b : ℝ) : dist (v a) (v b) = |a - b| := by
  rw [isometry_v.dist_eq, Real.dist_eq]

lemma re_eq_of_dist_eq {z w : ℍ} (h : dist z w = |log z.im - log w.im|) : z.re = w.re := by
  have hc := cosh_dist z w
  rw [h, Real.cosh_abs, Real.cosh_eq, Real.exp_sub, Real.exp_neg, Real.exp_sub,
    Real.exp_log z.im_pos, Real.exp_log w.im_pos] at hc
  have hz := z.im_pos
  have hw := w.im_pos
  have hd : dist (z : ℂ) w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]; rfl
  rw [hd] at hc
  field_simp at hc
  nlinarith [sq_nonneg (z.re - w.re)]

lemma seg_iff {L : ℝ} (hL : 0 ≤ L) (z : ℍ) :
    dist (v 0) z + dist z (v L) = L ↔ ∃ t ∈ Icc 0 L, z = v t := by
  constructor
  · intro h
    set s := log z.im with hs
    have h1 : |0 - s| ≤ dist (v 0) z := by
      have := dist_log_im_le (v 0) z
      rwa [v_im, Real.log_exp, Real.dist_eq] at this
    have h2 : |s - L| ≤ dist z (v L) := by
      have := dist_log_im_le z (v L)
      rwa [v_im, Real.log_exp, Real.dist_eq] at this
    have hs0 : 0 ≤ s := by cases abs_cases (0 - s) <;> cases abs_cases (s - L) <;> linarith
    have hsL : s ≤ L := by cases abs_cases (0 - s) <;> cases abs_cases (s - L) <;> linarith
    have heq : dist (v 0) z = |log (v 0).im - log z.im| := by
      rw [v_im, Real.log_exp]
      cases abs_cases (0 - s) <;> cases abs_cases (s - L) <;> linarith
    have hre := re_eq_of_dist_eq heq
    refine ⟨s, ⟨hs0, hsL⟩, UpperHalfPlane.ext (Complex.ext ?_ ?_)⟩
    · show z.re = (v s).re; rw [v_re, ← hre, v_re]
    · show z.im = (v s).im; rw [v_im, hs, Real.exp_log z.im_pos]
  · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
    rw [dist_v, dist_v, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

lemma centerSets_v_zero {L : ℝ} (hL : 0 ≤ L) : centerSets (v 0) (v L) 0 = v '' Icc 0 L := by
  ext z
  rw [show centerSets (v 0) (v L) 0 = {x | dist (v 0) x + dist x (v L) = dist (v 0) (v L)} from rfl,
    mem_ofPred_eq, dist_v, zero_sub, abs_neg, abs_of_nonneg hL, seg_iff hL, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

lemma diam_v_Icc {L : ℝ} (hL : 0 ≤ L) : diam (v '' Icc 0 L) = L := by
  rw [isometry_v.diam_image, Real.diam_Icc hL, sub_zero]

lemma centerSets_v_one {L : ℝ} (hL : 0 ≤ L) : centerSets (v 0) (v L) 1 = {v (L / 2)} := by
  ext z
  rw [centerSets_succ, centerSets_v_zero hL, diam_v_Icc hL, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ⟨ht0, htL⟩, rfl⟩, h⟩
    have h1 := h (v 0) ⟨0, ⟨le_rfl, hL⟩, rfl⟩
    have h2 := h (v L) ⟨L, ⟨hL, le_rfl⟩, rfl⟩
    rw [dist_v] at h1 h2
    congr 1
    cases abs_cases (t - 0) <;> cases abs_cases (t - L) <;> linarith
  · rintro rfl
    refine ⟨⟨L / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rintro _ ⟨s, ⟨hs0, hsL⟩, rfl⟩
    rw [dist_v]
    cases abs_cases (L / 2 - s) <;> linarith

lemma centerSets_v_succ {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    centerSets (v 0) (v L) (n + 1) = {v (L / 2)} := by
  induction n with
  | zero => exact centerSets_v_one hL
  | succ n ih =>
    ext z
    rw [centerSets_succ, ih, diam_singleton, zero_div, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩; exact h
    · rintro rfl
      exact ⟨rfl, fun x hx ↦ by rw [mem_singleton_iff.1 hx, dist_self]⟩

lemma iInter_centerSets_v {L : ℝ} (hL : 0 ≤ L) :
    ⋂ n, centerSets (v 0) (v L) n = {v (L / 2)} := by
  apply subset_antisymm
  · exact (iInter_subset _ 1).trans (centerSets_v_one hL).subset
  · rw [singleton_subset_iff, mem_iInter]
    intro n
    cases n with
    | zero =>
      rw [centerSets_v_zero hL]; exact ⟨L / 2, ⟨by linarith, by linarith⟩, rfl⟩
    | succ n => rw [centerSets_v_succ hL]; rfl

lemma isMetricCenter_v_iff {L : ℝ} (hL : 0 ≤ L) (c : ℍ) :
    IsMetricCenter (v 0) (v L) c ↔ c = v (L / 2) := by
  rw [IsMetricCenter, iInter_centerSets_v hL]
  constructor
  · intro h; exact (singleton_eq_singleton_iff.1 h).symm
  · rintro rfl; rfl

/- ### Transitivity -/

/-- Rotation about `i`. -/
noncomputable def rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![cos θ, sin θ; -sin θ, cos θ], by
    rw [Matrix.det_fin_two_of]; nlinarith [cos_sq_add_sin_sq θ]⟩

lemma coe_rot_smul (θ : ℝ) (z : ℍ) :
    ((rot θ • z : ℍ) : ℂ) = (cos θ * z + sin θ) / (-sin θ * z + cos θ) := by
  rw [coe_specialLinearGroup_apply]; simp [rot, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma denom_rot_ne_zero (θ : ℝ) (z : ℍ) : (-sin θ * (z : ℂ) + cos θ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, coe_re, coe_im, Complex.zero_im, Complex.add_re, Complex.mul_re,
    Complex.zero_re] at h1 h2
  have hz := z.im_pos
  have hs : sin θ = 0 := by nlinarith
  rw [hs] at h2
  nlinarith [cos_sq_add_sin_sq θ]

lemma rot_smul_I (θ : ℝ) : rot θ • I = I := by
  apply UpperHalfPlane.ext
  rw [coe_rot_smul, div_eq_iff (denom_rot_ne_zero θ I), coe_I]
  linear_combination (sin θ) * Complex.I_sq

lemma re_rot_smul (θ : ℝ) (z : ℍ) : (rot θ • z).re =
    (z.re * (cos θ ^ 2 - sin θ ^ 2) + cos θ * sin θ * (1 - z.re ^ 2 - z.im ^ 2)) /
      Complex.normSq (-sin θ * (z : ℂ) + cos θ) := by
  show ((rot θ • z : ℍ) : ℂ).re = _
  rw [coe_rot_smul, Complex.div_re, ← add_div]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.add_im, Complex.mul_im, Complex.neg_im, coe_re, coe_im]
  ring

lemma exists_rot_re_eq_zero (z : ℍ) : ∃ θ, (rot θ • z).re = 0 := by
  set f : ℝ → ℝ := fun θ ↦
    z.re * (cos θ ^ 2 - sin θ ^ 2) + cos θ * sin θ * (1 - z.re ^ 2 - z.im ^ 2) with hf
  have hc : Continuous f := by fun_prop
  have h0 : f 0 = z.re := by simp [f]
  have h1 : f (π / 2) = -z.re := by simp [f]
  have hmem : (0 : ℝ) ∈ uIcc (f 0) (f (π / 2)) := by
    rw [h0, h1, mem_uIcc]
    rcases le_total 0 z.re with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hc.continuousOn hmem
  exact ⟨θ, by rw [re_rot_smul]; simp only [f] at hθ; rw [hθ, zero_div]⟩

lemma eq_v_of_re_eq_zero {w : ℍ} (h : w.re = 0) : w = v (log w.im) :=
  UpperHalfPlane.ext (Complex.ext (by rw [coe_re, h]; rfl)
    (by rw [coe_im]; exact (Real.exp_log w.im_pos).symm))

lemma v_zero : v 0 = I :=
  UpperHalfPlane.ext (Complex.ext (by rw [coe_re, v_re, coe_I, Complex.I_re])
    (by rw [coe_im, v_im, Real.exp_zero, coe_I, Complex.I_im]))

lemma rot_half_pi_v (s : ℝ) : rot (π / 2) • v s = v (-s) := by
  apply UpperHalfPlane.ext
  rw [coe_rot_smul, cos_pi_div_two, sin_pi_div_two]
  have hv : ∀ t, ((v t : ℍ) : ℂ) = ⟨0, exp t⟩ := fun _ ↦ rfl
  rw [hv, hv]
  have hne : (-(1 : ℝ) * (⟨0, exp s⟩ : ℂ) + (0 : ℝ)) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [div_eq_iff hne]
  apply Complex.ext <;> simp [Real.exp_neg, -Complex.ofReal_exp]

lemma exists_SL2 (p q : ℍ) : ∃ g : SL(2, ℝ), g • p = v 0 ∧ g • q = v (dist p q) := by
  set g₁ : SL(2, ℝ) := (toSL2R p)⁻¹
  have hp : g₁ • p = I := by rw [inv_smul_eq_iff, toSL2R_smul_I]
  obtain ⟨θ, hθ⟩ := exists_rot_re_eq_zero (g₁ • q)
  have hw := eq_v_of_re_eq_zero hθ
  set s := log (rot θ • g₁ • q).im
  have hd : dist p q = |s| := by
    rw [← dist_smul (rot θ * g₁) p q, mul_smul, mul_smul, hp, rot_smul_I, ← v_zero, hw, dist_v,
      zero_sub, abs_neg]
  by_cases h : 0 ≤ s
  · refine ⟨rot θ * g₁, ?_, ?_⟩
    · rw [mul_smul, hp, rot_smul_I, v_zero]
    · rw [mul_smul, hw, hd, abs_of_nonneg h]
  · refine ⟨rot (π / 2) * (rot θ * g₁), ?_, ?_⟩
    · rw [mul_smul, mul_smul, hp, rot_smul_I, rot_smul_I, v_zero]
    · rw [mul_smul, mul_smul, hw, rot_half_pi_v, hd, abs_of_neg (lt_of_not_ge h)]

/- ### Centers and extensions in `ℍ` -/

lemma center_iff (p q c : ℍ) {g : SL(2, ℝ)} (hp : g • p = v 0) (hq : g • q = v (dist p q)) :
    IsMetricCenter p q c ↔ c = g⁻¹ • v (dist p q / 2) := by
  rw [← (IsometryEquiv.constSMul g).isMetricCenter_image]
  change IsMetricCenter (g • p) (g • q) (g • c) ↔ _
  rw [hp, hq, isMetricCenter_v_iff dist_nonneg, eq_inv_smul_iff]

lemma exists_unique_center (p q : ℍ) : ∃! c, IsMetricCenter p q c := by
  obtain ⟨g, hp, hq⟩ := exists_SL2 p q
  exact ⟨_, (center_iff p q _ hp hq).2 rfl, fun c hc ↦ (center_iff p q c hp hq).1 hc⟩

lemma dist_of_center {p q c : ℍ} (h : IsMetricCenter p q c) :
    dist p c = dist p q / 2 ∧ dist c q = dist p q / 2 := by
  obtain ⟨g, hp, hq⟩ := exists_SL2 p q
  rw [center_iff p q c hp hq] at h
  subst h
  constructor
  · rw [← dist_smul g, hp, smul_inv_smul, dist_v]
    rw [abs_of_nonpos (by linarith [dist_nonneg (x := p) (y := q)])]; ring
  · rw [← dist_smul g, hq, smul_inv_smul, dist_v]
    rw [abs_of_nonpos (by linarith [dist_nonneg (x := p) (y := q)])]; ring

/-- A point at half distance from both ends is the center. -/
lemma center_of_dist {p q c : ℍ} (h1 : dist p c = dist p q / 2) (h2 : dist c q = dist p q / 2) :
    IsMetricCenter p q c := by
  obtain ⟨g, hp, hq⟩ := exists_SL2 p q
  rw [center_iff p q c hp hq, eq_inv_smul_iff]
  have hD := dist_nonneg (x := p) (y := q)
  have hs : dist (v 0) (g • c) + dist (g • c) (v (dist p q)) = dist p q := by
    rw [← hp, ← hq, dist_smul, dist_smul, h1, h2]; ring
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := (seg_iff hD _).1 hs
  have h1' : dist (v 0) (g • c) = dist p q / 2 := by rw [← hp, dist_smul, h1]
  rw [ht, dist_v, zero_sub, abs_neg, abs_of_nonneg ht0] at h1'
  rw [ht, h1']

lemma cosh_dist_eq (z w : ℍ) :
    cosh (dist z w) = 1 + ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im) := by
  rw [cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]; rfl

/-- The extension point is unique. -/
lemma ext_unique {L : ℝ} (hL : 0 ≤ L) (y : ℍ) (h1 : dist (v 0) y = 2 * L)
    (h2 : dist (v L) y = L) : y = v (2 * L) := by
  rcases hL.eq_or_lt with rfl | hL
  · rw [mul_zero] at h1 ⊢; exact (dist_eq_zero.1 h1).symm
  have c1 := cosh_dist_eq (v 0) y
  have c2 := cosh_dist_eq (v L) y
  rw [h1, v_re, v_im, Real.exp_zero] at c1
  rw [h2, v_re, v_im] at c2
  set u := exp L with hu
  have hu1 : 1 < u := Real.one_lt_exp_iff.2 hL
  have he2 : exp (2 * L) = u ^ 2 := by rw [hu, sq, ← Real.exp_add]; ring_nf
  have hc1 : cosh (2 * L) = (u ^ 2 + (u ^ 2)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, he2]
  have hc2 : cosh L = (u + u⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  rw [hc1] at c1
  rw [hc2] at c2
  set a := y.re
  set b := y.im
  have hb : 0 < b := y.im_pos
  have hu0 : 0 < u := by linarith
  field_simp at c1 c2
  have hbu : b = u ^ 2 := by
    have key : (1 - u ^ 2) * (u ^ 2 - b) = 0 := by nlinarith
    rcases mul_eq_zero.1 key with h | h
    · nlinarith
    · linarith
  have ha : a = 0 := by
    rw [hbu] at c2
    nlinarith [sq_nonneg a]
  apply UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show a = (v (2 * L)).re; rw [ha, v_re]
  · show b = (v (2 * L)).im; rw [hbu, v_im, he2]

lemma exists_unique_extension (p q : ℍ) : ∃! x, IsMetricCenter p x q := by
  obtain ⟨g, hp, hq⟩ := exists_SL2 p q
  have hL := dist_nonneg (x := p) (y := q)
  set L := dist p q
  have key : ∀ x, IsMetricCenter p x q ↔ IsMetricCenter (v 0) (g • x) (v L) := by
    intro x
    rw [← (IsometryEquiv.constSMul g).isMetricCenter_image]
    change IsMetricCenter (g • p) (g • x) (g • q) ↔ _
    rw [hp, hq]
  refine ⟨g⁻¹ • v (2 * L), ?_, fun x hx ↦ ?_⟩
  · show IsMetricCenter p (g⁻¹ • v (2 * L)) q
    rw [key, smul_inv_smul, isMetricCenter_v_iff (by positivity)]; congr 1; ring
  · have hx' : IsMetricCenter p x q := hx
    rw [key] at hx'
    obtain ⟨h1, h2⟩ := dist_of_center hx'
    rw [dist_v, zero_sub, abs_neg, abs_of_nonneg hL] at h1
    have h1' : dist (v 0) (g • x) = 2 * L := by linarith
    have h2' : dist (v L) (g • x) = L := by rw [h2, h1']; ring
    rw [eq_inv_smul_iff]
    exact ext_unique hL _ h1' h2'

/- ### `ℍ` is not isometric to a Banach space -/

/-- The point `a + b i`. -/
noncomputable def pt (a b : ℝ) (hb : 0 < b) : ℍ := mk ⟨a, b⟩ hb

lemma cosh_dist_pt (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    cosh (dist (pt a b hb) (pt c d hd)) = 1 + ((a - c) ^ 2 + (b - d) ^ 2) / (2 * b * d) :=
  cosh_dist_eq _ _

lemma center_of_cosh {z c w : ℍ} (K : ℝ) (h1 : cosh (dist z c) = K) (h2 : cosh (dist c w) = K)
    (h3 : cosh (dist z w) = 2 * K ^ 2 - 1) : IsMetricCenter z w c := by
  have e1 : dist z c = dist c w := by
    have := le_antisymm (Real.cosh_le_cosh.1 (h1.trans h2.symm).le)
      (Real.cosh_le_cosh.1 (h2.trans h1.symm).le)
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at this
  have e2 : dist z w = 2 * dist z c := by
    have hc : cosh (2 * dist z c) = cosh (dist z w) := by
      rw [Real.cosh_two_mul, h3, h1]
      have := Real.cosh_sq (dist z c)
      rw [h1] at this
      linarith
    have := le_antisymm (Real.cosh_le_cosh.1 hc.le) (Real.cosh_le_cosh.1 hc.ge)
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)] at this
    exact this.symm
  exact center_of_dist (by rw [e2]; ring) (by rw [← e1, e2]; ring)

theorem not_isometric_normed (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℍ ≃ᵢ F) : False := by
  -- the points
  let i₁ := pt 0 1 one_pos
  let i₂ := pt 0 2 two_pos
  let p₃ := pt 1 1 one_pos
  let a₁ := pt (3 / 2) (1 / 2) (by norm_num)
  let a₂ := pt (-3 / 5) (1 / 5) (by norm_num)
  let a₃ := pt 6 2 two_pos
  let b₁ := pt 0 4 (by norm_num)
  let b₂ := pt 0 (1 / 4) (by norm_num)
  let b₃ := pt (33 / 17) (4 / 17) (by norm_num)
  -- the six centers
  have c1 : IsMetricCenter i₁ a₁ p₃ :=
    center_of_cosh (3 / 2) (by rw [cosh_dist_pt]; norm_num) (by rw [cosh_dist_pt]; norm_num)
      (by rw [cosh_dist_pt]; norm_num)
  have c2 : IsMetricCenter a₁ a₂ i₁ :=
    center_of_cosh (7 / 2) (by rw [cosh_dist_pt]; norm_num) (by rw [cosh_dist_pt]; norm_num)
      (by rw [cosh_dist_pt]; norm_num)
  have c3 : IsMetricCenter a₂ a₃ i₂ :=
    center_of_cosh (11 / 2) (by rw [cosh_dist_pt]; norm_num) (by rw [cosh_dist_pt]; norm_num)
      (by rw [cosh_dist_pt]; norm_num)
  have c4 : IsMetricCenter i₁ b₁ i₂ :=
    center_of_cosh (5 / 4) (by rw [cosh_dist_pt]; norm_num) (by rw [cosh_dist_pt]; norm_num)
      (by rw [cosh_dist_pt]; norm_num)
  have c5 : IsMetricCenter b₁ b₂ i₁ :=
    center_of_cosh (17 / 8) (by rw [cosh_dist_pt]; norm_num) (by rw [cosh_dist_pt]; norm_num)
      (by rw [cosh_dist_pt]; norm_num)
  have c6 : IsMetricCenter b₂ b₃ p₃ :=
    center_of_cosh (33 / 8) (by rw [cosh_dist_pt]; norm_num) (by rw [cosh_dist_pt]; norm_num)
      (by rw [cosh_dist_pt]; norm_num)
  -- in `F` the centers are midpoints
  have m : ∀ {z w c : ℍ}, IsMetricCenter z w c → φ c = (2⁻¹ : ℝ) • (φ z + φ w) := by
    intro z w c h
    rw [← φ.isMetricCenter_image] at h
    rw [h.eq_midpoint, midpoint_eq_smul_add, invOf_eq_inv]
  have e1 := m c1
  have e2 := m c2
  have e3 := m c3
  have e4 := m c4
  have e5 := m c5
  have e6 := m c6
  have key : φ a₃ = φ b₃ := by
    linear_combination (norm := module) (-2 : ℝ) • e1 + (2 : ℝ) • e2 - (2 : ℝ) • e3 +
      (2 : ℝ) • e4 - (2 : ℝ) • e5 + (2 : ℝ) • e6
  have hre := congrArg UpperHalfPlane.re (φ.injective key)
  simp only [a₃, b₃, pt, UpperHalfPlane.re] at hre
  norm_num at hre


theorem scottish_book_69 : type_of% ScottishBook69.scottish_book_69 := by
  intro h
  simp only [statement_isMetricCenter_iff] at h
  obtain ⟨F, _, _, _, ⟨φ⟩⟩ := h ℍ exists_unique_center exists_unique_extension
  exact not_isometric_normed F φ

end Funktor.ScottishBook69
