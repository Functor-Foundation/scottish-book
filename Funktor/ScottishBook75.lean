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
import FormalConjectures.ScottishBook.«75»
import Funktor.ScottishBook55

/-!
# Scottish Book Problem 75: boundedness near `αR`

Proof of `ScottishBook75.scottish_book_75` from Problem 55 (as in the addendum). By Problem 55,
`W = V ∘ φ` with `φ` affine and `φ(R)` bounded. Then `φ(α r) = φ 0 + α (φ r - φ 0)` is bounded on
`R`, and `φ` moves points by at most `‖φ.linear‖` times their distance, so `φ` maps the
`δ`-neighbourhood of `αR` into a ball, on which the continuous `V` is bounded; this holds for every
`δ` and every `α`, including `0` (`variants.forall_delta`).

Proof of `ScottishBook75.scottish_book_75.variants.banach` by our own elementary example on `ℓ²`
(not Pestov's): `W(x) = Σ (1/16)ⁿ xₙ² - Σ (1/2)ⁿ xₙ`, written as `⟪Dx, Dx⟫ - ⟪u, x⟫` with the
diagonal operator `D x = ((1/4)ⁿ xₙ)` and `u = ((1/2)ⁿ)`. On `R = {8ⁿ eₙ}` it vanishes, and near
`8ⁿ eₙ` it changes by at most `3 + ‖u‖`, while `W(8ⁿ eₙ / 2) = -4ⁿ/4`. The same example is unbounded
on `αR` for every `α ∉ {0, 1}` (`variants.banach_every_alpha`). For a homogeneous function of any
degree the answer is positive (`variants.homogeneous`, `δ = |α| ε`).
-/

open ScottishBook75
open scoped InnerProductSpace RealInnerProductSpace
open Metric Bornology

namespace Funktor.ScottishBook75

theorem scottish_book_75.variants.forall_delta :
    type_of% ScottishBook75.scottish_book_75.variants.forall_delta := by
  intro n W R α ε hε hW δ
  obtain ⟨m, φ, V, hWV, hφR⟩ := Funktor.ScottishBook55.scottish_book_55 n W R ε hε hW
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 hφR
  set L := LinearMap.toContinuousLinearMap φ.linear with hL
  have hlin : ∀ x y, φ x - φ y = L (x - y) := by
    intro x y
    have h := φ.linearMap_vsub x y
    simp only [vsub_eq_sub] at h
    rw [hL, LinearMap.coe_toContinuousLinearMap', h]
  set B := ‖φ 0‖ + |α| * (C + ‖φ 0‖) + ‖L‖ * δ
  have hBall : φ '' Metric.thickening δ ((fun x ↦ α • x) '' R) ⊆ Metric.closedBall 0 B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, hxr⟩ := Metric.mem_thickening_iff.1 hx
    have hφr : ‖φ r‖ ≤ C := hC _ ⟨r, hr, rfl⟩
    have h1 : φ (α • r) = φ 0 + α • (φ r - φ 0) := by
      have e1 := hlin (α • r) 0
      have e2 := hlin r 0
      rw [sub_zero] at e1 e2
      rw [L.map_smul α r, ← e2] at e1
      rw [← e1, add_sub_cancel]
    have h2 : ‖φ x - φ (α • r)‖ ≤ ‖L‖ * δ := by
      rw [hlin]
      calc ‖L (x - α • r)‖ ≤ ‖L‖ * ‖x - α • r‖ := L.le_opNorm _
        _ ≤ ‖L‖ * δ := by
          gcongr
          rw [← dist_eq_norm]
          exact hxr.le
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖φ x‖ = ‖φ (α • r) + (φ x - φ (α • r))‖ := by rw [add_sub_cancel]
      _ ≤ ‖φ (α • r)‖ + ‖φ x - φ (α • r)‖ := norm_add_le _ _
      _ ≤ ‖φ 0‖ + |α| * (C + ‖φ 0‖) + ‖L‖ * δ := by
        gcongr
        rw [h1]
        calc ‖φ 0 + α • (φ r - φ 0)‖ ≤ ‖φ 0‖ + ‖α • (φ r - φ 0)‖ := norm_add_le _ _
          _ = ‖φ 0‖ + |α| * ‖φ r - φ 0‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖φ 0‖ + |α| * (C + ‖φ 0‖) := by
            gcongr
            exact (norm_sub_le _ _).trans (by linarith)
  have hcontV : Continuous (ev V) := by
    unfold ev
    exact (MvPolynomial.continuous_eval V).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i)
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) B).image hcontV).isBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨φ x, hBall ⟨x, hx, rfl⟩, ?_⟩
  exact (hWV x).symm

theorem scottish_book_75 : type_of% ScottishBook75.scottish_book_75 := by
  intro n W R α ε hα hε hW
  exact ⟨1, one_pos, scottish_book_75.variants.forall_delta n W R α ε hε hW 1⟩

namespace Banach

lemma quarter_pow_mul_le (n : ℕ) (a : ℝ) : ‖(1 / 4 : ℝ) ^ n * a‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by norm_num))

/-- `x ↦ ((1/4)ⁿ xₙ)`. -/
noncomputable def diagFun (x : L2) : L2 :=
  ⟨fun n ↦ (1 / 4 : ℝ) ^ n * x n, (lp.memℓp x).mono' fun n ↦ quarter_pow_mul_le n (x n)⟩

@[simp] lemma diagFun_apply (x : L2) (n : ℕ) : diagFun x n = (1 / 4 : ℝ) ^ n * x n := rfl

lemma norm_diagFun_le (x : L2) : ‖diagFun x‖ ≤ ‖x‖ :=
  lp.norm_mono (by norm_num) fun n ↦ quarter_pow_mul_le n (x n)

/-- The diagonal operator `x ↦ ((1/4)ⁿ xₙ)` on `ℓ²`, of norm at most `1`. -/
noncomputable def diag : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := diagFun
      map_add' := fun x y ↦ by ext n; simp [mul_add]
      map_smul' := fun c x ↦ by ext n; simp; ring }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_diagFun_le x

@[simp] lemma diag_apply (x : L2) (n : ℕ) : diag x n = (1 / 4 : ℝ) ^ n * x n := rfl

lemma norm_diag_le (x : L2) : ‖diag x‖ ≤ ‖x‖ := norm_diagFun_le x

lemma memℓp_half_pow : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h2 : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast, norm_pow, ← pow_mul]
  simp_rw [mul_comm _ 2, pow_mul]
  norm_num

/-- `u = ((1/2)ⁿ) ∈ ℓ²`. -/
noncomputable def u : L2 := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, memℓp_half_pow⟩

@[simp] lemma u_apply (n : ℕ) : u n = (1 / 2 : ℝ) ^ n := rfl

/-- The points `rₙ = 8ⁿ eₙ`. -/
noncomputable def r (n : ℕ) : L2 := lp.single 2 n ((8 : ℝ) ^ n)

lemma diag_r (n : ℕ) : diag (r n) = lp.single 2 n ((2 : ℝ) ^ n) := by
  ext j
  simp only [diag_apply, r, lp.single_apply]
  by_cases h : j = n
  · subst h; simp only [Pi.single_eq_same]; rw [← mul_pow]; norm_num
  · simp [Pi.single_eq_of_ne h]

lemma inner_diag_r_self (n : ℕ) : ⟪diag (r n), diag (r n)⟫ = (4 : ℝ) ^ n := by
  rw [real_inner_self_eq_norm_sq, diag_r, lp.norm_single (by norm_num)]
  rw [Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm, pow_mul]; norm_num

lemma inner_u_r (n : ℕ) : ⟪u, r n⟫ = (4 : ℝ) ^ n := by
  rw [r, lp.inner_single_right, u_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← mul_pow]; norm_num

lemma abs_inner_diag_r_le (n : ℕ) (h : L2) : |⟪diag (r n), diag h⟫| ≤ ‖h‖ := by
  rw [diag_r, lp.inner_single_left, diag_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  calc |(1 / 4 : ℝ) ^ n * h n * 2 ^ n| = (1 / 2 : ℝ) ^ n * |h n| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ n),
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
        rw [mul_comm _ (|h n|), mul_assoc, ← mul_pow]; norm_num; ring
    _ ≤ |h n| := mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm (by norm_num) h n

/-- The polynomial `W(x) = ⟪Dx, Dx⟫ - ⟪u, x⟫ = Σ (1/16)ⁿ xₙ² - Σ (1/2)ⁿ xₙ`. -/
noncomputable def W (x : L2) : ℝ := ⟪diag x, diag x⟫ - ⟪u, x⟫

lemma W_r_add (n : ℕ) (h : L2) :
    W (r n + h) = 2 * ⟪diag (r n), diag h⟫ + ⟪diag h, diag h⟫ - ⟪u, h⟫ := by
  have e := inner_diag_r_self n
  have e' := inner_u_r n
  simp only [W, map_add, inner_add_left, inner_add_right, real_inner_comm (diag (r n)) (diag h)]
  rw [e, e']; ring

lemma W_half_r (n : ℕ) : W ((1 / 2 : ℝ) • r n) = -((4 : ℝ) ^ n / 4) := by
  simp only [W, map_smul, inner_smul_left, inner_smul_right, inner_diag_r_self, inner_u_r,
    conj_trivial]
  ring

lemma abs_W_le (x : L2) (n : ℕ) (hx : dist x (r n) < 1) : |W x| ≤ 3 + ‖u‖ := by
  set h := x - r n with hh
  have hx' : x = r n + h := by rw [hh]; abel
  have hn : ‖h‖ < 1 := by rwa [hh, ← dist_eq_norm]
  rw [hx', W_r_add]
  have h1 := abs_inner_diag_r_le n h
  have h2 : |⟪diag h, diag h⟫| ≤ 1 := by
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)]
    have := norm_diag_le h
    nlinarith [norm_nonneg (diag h)]
  have h3 : |⟪u, h⟫| ≤ ‖u‖ := by
    calc |⟪u, h⟫| ≤ ‖u‖ * ‖h‖ := abs_real_inner_le_norm u h
      _ ≤ ‖u‖ * 1 := by gcongr
      _ = ‖u‖ := mul_one _
  calc |2 * ⟪diag (r n), diag h⟫ + ⟪diag h, diag h⟫ - ⟪u, h⟫|
      ≤ 2 * |⟪diag (r n), diag h⟫| + |⟪diag h, diag h⟫| + |⟪u, h⟫| := by
        have := abs_sub (2 * ⟪diag (r n), diag h⟫ + ⟪diag h, diag h⟫) ⟪u, h⟫
        have := abs_add_le (2 * ⟪diag (r n), diag h⟫) ⟪diag h, diag h⟫
        rw [abs_mul, abs_two] at this
        linarith
    _ ≤ 3 + ‖u‖ := by linarith

lemma W_smul_r (α : ℝ) (n : ℕ) : W (α • r n) = (α ^ 2 - α) * (4 : ℝ) ^ n := by
  simp only [W, map_smul, inner_smul_left, inner_smul_right, inner_diag_r_self, inner_u_r,
    conj_trivial]
  ring

/-- `W` is bounded on the `1`-neighbourhood of `R = {rₙ}`. -/
lemma isBounded_W_thickening : IsBounded (W '' thickening 1 (Set.range r)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨3 + ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨n, rfl⟩, hd⟩ := mem_thickening_iff.1 hx
  rw [Real.norm_eq_abs]
  exact abs_W_le x n hd

/-- For `α ∉ {0, 1}`, `W` is unbounded on `αR`, since `W(α rₙ) = (α² - α) 4ⁿ`. -/
lemma not_isBounded_W_smul (α : ℝ) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    ¬ IsBounded (W '' ((fun x ↦ α • x) '' Set.range r)) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  have hc : 0 < |α ^ 2 - α| := abs_pos.2 (by
    rw [sq, ← mul_sub_one]; exact mul_ne_zero h0 (sub_ne_zero.2 h1))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / |α ^ 2 - α|) (by norm_num : (1 : ℝ) < 4)
  have := hC _ ⟨_, ⟨r n, ⟨n, rfl⟩, rfl⟩, rfl⟩
  rw [W_smul_r, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at this
  rw [div_lt_iff₀ hc] at hn
  linarith

/-- `W` as `B x x + L x + 0` with continuous `B` and `L`. -/
lemma W_eq : (fun x ↦ (innerSL ℝ).bilinearComp diag diag x x + (-innerSL ℝ u) x + 0) = W := by
  funext x
  simp [W, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, sub_eq_add_neg]

end Banach

open Banach in
theorem scottish_book_75.variants.banach_every_alpha :
    type_of% ScottishBook75.scottish_book_75.variants.banach_every_alpha := by
  refine ⟨(innerSL ℝ).bilinearComp diag diag, -innerSL ℝ u, 0, Set.range r, 1, one_pos, ?_,
    fun α h0 h1 ↦ ?_⟩
  · rw [W_eq]; exact isBounded_W_thickening
  · rw [W_eq]; exact not_isBounded_W_smul α h0 h1

theorem scottish_book_75.variants.banach :
    type_of% ScottishBook75.scottish_book_75.variants.banach := by
  intro hall
  obtain ⟨B, L, c, R, ε, hε, hbdd, hun⟩ := scottish_book_75.variants.banach_every_alpha
  obtain ⟨δ, hδ, hb⟩ := hall B L c R (1 / 2) ε (by norm_num) hε hbdd
  exact hun (1 / 2) (by norm_num) (by norm_num) (hb.subset (Set.image_mono
    (self_subset_thickening hδ _)))

/-- With a homogeneous function of degree `k` the answer is positive, with `δ = |α| ε`. -/
theorem scottish_book_75.variants.homogeneous :
    type_of% @ScottishBook75.scottish_book_75.variants.homogeneous := by
  intro E _ _ f k hf R α ε hα hε h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  refine ⟨|α| * ε, by positivity, isBounded_iff_forall_norm_le.2 ⟨|α| ^ k * C, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := mem_thickening_iff.1 hx
  have hy : α⁻¹ • x ∈ thickening ε R := by
    refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
    have : α⁻¹ • x - z = α⁻¹ • (x - α • z) := by rw [smul_sub, inv_smul_smul₀ hα]
    rw [dist_eq_norm, this, norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm]
    rw [inv_mul_lt_iff₀ (abs_pos.2 hα)]; exact hd
  have hfx : f x = α ^ k * f (α⁻¹ • x) := by rw [← hf, smul_inv_smul₀ hα]
  calc ‖f x‖ = |α| ^ k * ‖f (α⁻¹ • x)‖ := by rw [hfx, norm_mul, norm_pow, Real.norm_eq_abs]
    _ ≤ |α| ^ k * C := by gcongr; exact hC _ ⟨_, hy, rfl⟩

example : type_of% @scottish_book_75 = type_of% @_root_.ScottishBook75.scottish_book_75 := rfl
example : type_of% @scottish_book_75.variants.forall_delta =
    type_of% @ScottishBook75.scottish_book_75.variants.forall_delta := rfl
example : type_of% @scottish_book_75.variants.banach =
    type_of% @ScottishBook75.scottish_book_75.variants.banach := rfl
example : type_of% @scottish_book_75.variants.banach_every_alpha =
    type_of% @ScottishBook75.scottish_book_75.variants.banach_every_alpha := rfl
example : type_of% @scottish_book_75.variants.homogeneous.{0} =
    type_of% @ScottishBook75.scottish_book_75.variants.homogeneous.{0} := rfl

end Funktor.ScottishBook75
