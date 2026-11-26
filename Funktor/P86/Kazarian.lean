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

import Funktor.ScottishBook86
import FormalConjecturesForMathlib.MeasureTheory.Function.L2Space.BoundedOrthonormal
import FormalConjecturesForMathlib.Analysis.InnerProductSpace.OrthogonalSpan
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Scottish Book Problem 86: Kazarian's theorem

A proof of `ScottishBook86.scottish_book_86.variants.kazarian`: a uniformly bounded orthonormal
sequence in `L²[0, 1]` whose orthogonal complement is infinite-dimensional and contains no nonzero
bounded function (K. S. Kazarian, Proc. Amer. Math. Soc. 110 (1990); the `L^∞` version is due to
Kashin and Olevskii according to Kazarian). The proof is our own simplification of Kazarian's
scheme: Kazarian's packets (`BoundedOrthonormal.exists_orthonormal_ae_abs_le_of_countable`) turn
an orthonormal family `e` of bounded functions without a common bound, together with a bounded
orthonormal pool orthogonal to it, into a uniformly bounded orthonormal sequence with the same span;
the work is to choose `e` and the pool so that the complement contains the linearly independent
vectors `g_l` (mathematically it is their closed span; this is not formalised) and no nonzero
bounded function. Instead of Kazarian's Helmert-type matrices we use the
Gram–Schmidt process.

## Walsh-type systems on intervals (steps K2, K3)

`walshVec a ℓ m = ℓ^{-1/2} walsh ℓ m (x - a)` on `[a, a + ℓ) ⊆ [0, 1]`, zero elsewhere: an
orthonormal system bounded by `ℓ^{-1/2}`, complete in `L²[a, a + ℓ)`; without `m = 0` its closed
span consists of the functions with zero mean (`exists_ae_eq_const_of_inner_walshVec`). The pool of
Kazarian's packets is `pool = walshVec 0 (2 / 3)`; the rest `[2 / 3, 1)` is cut into cells of
length `4^{-(p + 1)}` carrying the systems `cellVec p`.

## The complement (steps K4, K5)

With `u_p = cellVec p 0` and `C_i = √2^{-i}`, the vectors `gvec l = Σ_i C_i u_{(l, i)}` (pairs
through `Nat.pair`) are orthogonal to the pool, to every `cellVec p (m + 1)`, and to the vectors
`vvec l i = u_{(l, i)} - √2 u_{(l, i + 1)}`. The family `e` consists of the non-constant cell
functions `famOne` and the Gram–Schmidt vectors `famTwo` of the `vvec`.

## Conclusion (step K6)

`mem_orthogonal_span_famE_pool_iff`: the complement of `e` and the pool is cut out by
orthogonality to the pool, to every `cellVec p (m + 1)` and to every `vvec l i`. It contains the
linearly independent `gvec l` (`not_finiteDimensional_orthogonal_span_famE_pool`). If `g` in it is
bounded by `M`, then `s_p = ⟪u_p, g⟫` satisfies `|s_p| ≤ M 2^{-(p + 1)}` and
`s_{(l, 0)} = √2^i s_{(l, i)}`, so every `s_p` vanishes, and `g = 0` on the pool's interval and on
every cell (`eq_zero_of_mem_orthogonal_of_boundedBy`).
-/

open MeasureTheory Set Filter ScottishBook86 ScottishBook86Walsh InnerProductSpace
open scoped Interval

namespace Funktor.ScottishBook86.Kazarian

/-- The `m`-th Walsh-type function on `[a, a + ℓ)`, normalised in `L²`, zero elsewhere. -/
noncomputable def walshFun (a ℓ : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Ico a (a + ℓ)).indicator fun x ↦ (Real.sqrt ℓ)⁻¹ * walsh ℓ m (x - a)

theorem measurable_walshFun (a ℓ : ℝ) (m : ℕ) : Measurable (walshFun a ℓ m) :=
  (measurable_const.mul ((measurable_walsh ℓ m).comp (measurable_id.sub_const a))).indicator
    measurableSet_Ico

theorem abs_walshFun_le (a ℓ : ℝ) (m : ℕ) (x : ℝ) : |walshFun a ℓ m x| ≤ (Real.sqrt ℓ)⁻¹ := by
  unfold walshFun
  by_cases hx : x ∈ Ico a (a + ℓ)
  · rw [indicator_of_mem hx, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt ℓ)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (abs_walsh_le _ _ _)
  · rw [indicator_of_notMem hx, abs_zero]; positivity

theorem memLp_walshFun (a ℓ : ℝ) (m : ℕ) : MemLp (walshFun a ℓ m) 2 μ :=
  MemLp.of_bound (measurable_walshFun a ℓ m).aestronglyMeasurable (Real.sqrt ℓ)⁻¹
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_walshFun_le a ℓ m x)

/-- The Walsh-type orthonormal system of `L²[a, a + ℓ)`, as vectors of `L²[0, 1]`. -/
noncomputable def walshVec (a ℓ : ℝ) (m : ℕ) : Lp ℝ 2 μ := (memLp_walshFun a ℓ m).toLp _

theorem walshVec_ae_eq (a ℓ : ℝ) (m : ℕ) : walshVec a ℓ m =ᵐ[μ] walshFun a ℓ m :=
  (memLp_walshFun a ℓ m).coeFn_toLp

theorem ae_abs_walshVec_le (a ℓ : ℝ) (m : ℕ) :
    ∀ᵐ x ∂μ, |walshVec a ℓ m x| ≤ (Real.sqrt ℓ)⁻¹ := by
  filter_upwards [walshVec_ae_eq a ℓ m] with x hx
  rw [hx]; exact abs_walshFun_le a ℓ m x

variable {a ℓ : ℝ}

/-- Integrals against `μ` of functions supported in `[a, a + ℓ) ⊆ [0, 1]`. -/
theorem integral_indicator_Ico_eq_intervalIntegral (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1)
    (f : ℝ → ℝ) :
    ∫ x, (Ico a (a + ℓ)).indicator f x ∂μ = ∫ x in a..(a + ℓ), f x := by
  unfold μ
  rw [setIntegral_indicator measurableSet_Ico,
    show Icc (0 : ℝ) 1 ∩ Ico a (a + ℓ) = Ico a (a + ℓ) from
      inter_eq_right.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc ha h1)),
    intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

/-- A property holding `μ`-almost everywhere on `(a, a + ℓ) ⊆ [0, 1]` holds for Lebesgue-almost
every point of `Ι a (a + ℓ)`. -/
theorem ae_uIoc_of_ae_Ioo (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂μ, x ∈ Ioo a (a + ℓ) → P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι a (a + ℓ) → P x := by
  have h2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (0 : ℝ) 1 → x ∈ Ioo a (a + ℓ) → P x :=
    (ae_restrict_iff' measurableSet_Icc).1 h
  have h3 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a + ℓ := by simp [ae_iff, measure_singleton]
  filter_upwards [h2, h3] with x hx hxb hmem
  rw [Set.uIoc_of_le (by linarith)] at hmem
  have hI : x ∈ Ioo a (a + ℓ) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩
  exact hx ⟨ha.trans hI.1.le, hI.2.le.trans h1⟩ hI

theorem inner_walshVec (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1) (m : ℕ) (g : Lp ℝ 2 μ) :
    inner ℝ (walshVec a ℓ m) g =
      (Real.sqrt ℓ)⁻¹ * ∫ x in a..(a + ℓ), walsh ℓ m (x - a) * g x := by
  rw [L2.inner_def]
  have : (fun x ↦ inner ℝ (walshVec a ℓ m x) (g x)) =ᵐ[μ] fun x ↦ (Ico a (a + ℓ)).indicator
      (fun x ↦ (Real.sqrt ℓ)⁻¹ * (walsh ℓ m (x - a) * g x)) x := by
    filter_upwards [walshVec_ae_eq a ℓ m] with x hx
    rw [hx, walshFun, real_inner_eq_re_inner, RCLike.inner_apply]
    by_cases hx : x ∈ Ico a (a + ℓ)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [conj_trivial, RCLike.re_to_real]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [integral_congr_ae this, integral_indicator_Ico_eq_intervalIntegral ha hℓ h1,
    intervalIntegral.integral_const_mul]

/-- Change of variables `x = y + a`. -/
theorem integral_comp_sub_start (F : ℝ → ℝ) :
    ∫ x in a..(a + ℓ), F (x - a) = ∫ y in (0 : ℝ)..ℓ, F y := by
  rw [intervalIntegral.integral_comp_sub_right]; simp

theorem orthonormal_walshVec (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1) :
    Orthonormal ℝ (walshVec a ℓ) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_walshVec ha hℓ h1]
  have : ∫ x in a..(a + ℓ), walsh ℓ m (x - a) * walshVec a ℓ n x =
      ∫ x in a..(a + ℓ), walsh ℓ m (x - a) * ((Real.sqrt ℓ)⁻¹ * walsh ℓ n (x - a)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_Ioo ha hℓ h1
      (P := fun x ↦ x ∈ Ico a (a + ℓ) ∧ walshVec a ℓ n x = walshFun a ℓ n x)
      ((walshVec_ae_eq a ℓ n).mono fun x hx hI ↦ ⟨Ioo_subset_Ico_self hI, hx⟩)] with x hx hmem
    obtain ⟨hI, hx⟩ := hx hmem
    rw [hx, walshFun, indicator_of_mem hI]
  rw [this]
  simp_rw [mul_left_comm _ (Real.sqrt ℓ)⁻¹]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_sub_start (fun y ↦ walsh ℓ m y * walsh ℓ n y), integral_walsh_mul_walsh hℓ,
    ← mul_assoc]
  have hs : (Real.sqrt ℓ)⁻¹ * (Real.sqrt ℓ)⁻¹ * ℓ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hℓ.le, inv_mul_cancel₀ hℓ.ne']
  split_ifs <;> simp [hs]

/-- Completeness of the Walsh-type system on `[a, a + ℓ)` without its constant function: a vector
orthogonal to `walshVec a ℓ m` for every `m ≠ 0` is almost everywhere constant on `(a, a + ℓ)`. -/
theorem exists_ae_eq_const_of_inner_walshVec (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1)
    (g : Lp ℝ 2 μ) (hg : ∀ m, m ≠ 0 → inner ℝ (walshVec a ℓ m) g = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ Ioo a (a + ℓ) → g x = c := by
  have hint : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  have hgi : IntervalIntegrable g volume a (a + ℓ) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
    have h01 : IntegrableOn g (Icc 0 1) volume := hint
    exact h01.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha h1))
  set c : ℝ := ℓ⁻¹ * ∫ x in a..(a + ℓ), g x
  refine ⟨c, ?_⟩
  set h : ℝ → ℝ := fun y ↦ g (y + a) - c
  have hgi' : IntervalIntegrable (fun y ↦ g (y + a)) volume 0 ℓ := by
    have := hgi.comp_add_right a
    simpa using this
  have hhi : IntervalIntegrable h volume 0 ℓ := hgi'.sub intervalIntegrable_const
  have hshift : ∀ F : ℝ → ℝ, ∫ x in a..(a + ℓ), F x = ∫ y in (0 : ℝ)..ℓ, F (y + a) := by
    intro F
    rw [intervalIntegral.integral_comp_add_right F a, zero_add, add_comm ℓ a]
  have hwi : ∀ m, ∀ {F : ℝ → ℝ}, IntervalIntegrable F volume 0 ℓ →
      IntervalIntegrable (fun y ↦ walsh ℓ m y * F y) volume 0 ℓ := fun m F hF ↦
    ⟨hF.1.bdd_mul (measurable_walsh ℓ m).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_walsh_le _ _ _),
      hF.2.bdd_mul (measurable_walsh ℓ m).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_walsh_le _ _ _)⟩
  have hw : ∀ m, ∫ y in (0 : ℝ)..ℓ, walsh ℓ m y * h y = 0 := by
    intro m
    have hc : IntervalIntegrable (fun y ↦ walsh ℓ m y * c) volume 0 ℓ :=
      hwi m (F := fun _ ↦ c) intervalIntegrable_const
    simp only [h, mul_sub]
    rw [intervalIntegral.integral_sub (hwi m hgi') hc, intervalIntegral.integral_mul_const]
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [walsh_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [← hshift (fun x ↦ g x)]
      simp only [c]
      field_simp
      ring
    · rw [integral_walsh_eq_zero hℓ hm, zero_mul, sub_zero]
      have := hg m hm
      rw [inner_walshVec ha hℓ h1, hshift (fun x ↦ walsh ℓ m (x - a) * g x)] at this
      simp only [add_sub_cancel_right] at this
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have key := intervalIntegral.ae_eq_zero_of_integral_dyadic_eq_zero hℓ hhi
    (integral_cell_eq_zero hℓ hhi hw)
  have key' := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae key
  refine ae_restrict_of_ae ?_
  filter_upwards [key'] with x hx hmem
  have := hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  simp only [h, sub_add_cancel] at this
  linarith

theorem ae_eq_zero_of_forall_inner_walshVec (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1)
    (g : Lp ℝ 2 μ) (hg : ∀ m, inner ℝ (walshVec a ℓ m) g = 0) :
    ∀ᵐ x ∂μ, x ∈ Ioo a (a + ℓ) → g x = 0 := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_inner_walshVec ha hℓ h1 g fun m _ ↦ hg m
  have h0 := hg 0
  rw [inner_walshVec ha hℓ h1] at h0
  have hint : ∫ x in a..(a + ℓ), walsh ℓ 0 (x - a) * g x = ℓ * c := by
    have : ∫ x in a..(a + ℓ), walsh ℓ 0 (x - a) * g x = ∫ _ in a..(a + ℓ), c := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo ha hℓ h1 hc] with x hx hmem
      rw [walsh_zero, one_mul, hx hmem]
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint] at h0
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (by positivity)
    · exact (mul_eq_zero.1 h).resolve_left hℓ.ne'
  filter_upwards [hc] with x hx hmem
  rw [hx hmem, hc0]

/- ### Supports -/

theorem walshVec_ae_eq_zero_of_notMem (a ℓ : ℝ) (m : ℕ) :
    ∀ᵐ x ∂μ, x ∉ Ico a (a + ℓ) → walshVec a ℓ m x = 0 := by
  filter_upwards [walshVec_ae_eq a ℓ m] with x hx hmem
  rw [hx, walshFun, indicator_of_notMem hmem]

/-- A vector vanishing on `(a, a + ℓ)` is orthogonal to the Walsh-type system of `[a, a + ℓ)`. -/
theorem inner_walshVec_eq_zero_of_ae (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1) (m : ℕ)
    {g : Lp ℝ 2 μ} (hg : ∀ᵐ x ∂μ, x ∈ Ioo a (a + ℓ) → g x = 0) :
    inner ℝ (walshVec a ℓ m) g = 0 := by
  rw [inner_walshVec ha hℓ h1]
  have : ∫ x in a..(a + ℓ), walsh ℓ m (x - a) * g x = ∫ _ in a..(a + ℓ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_Ioo ha hℓ h1 hg] with x hx hmem
    rw [hx hmem, mul_zero]
  rw [this]; simp

/-- Walsh-type systems of disjoint intervals are orthogonal. -/
theorem inner_walshVec_walshVec_of_disjoint {a' ℓ' : ℝ} (ha : 0 ≤ a) (hℓ : 0 < ℓ)
    (h1 : a + ℓ ≤ 1) (h : a + ℓ ≤ a' ∨ a' + ℓ' ≤ a) (m m' : ℕ) :
    inner ℝ (walshVec a ℓ m) (walshVec a' ℓ' m') = 0 := by
  refine inner_walshVec_eq_zero_of_ae ha hℓ h1 m ?_
  filter_upwards [walshVec_ae_eq_zero_of_notMem a' ℓ' m'] with x hx hmem
  refine hx fun h' ↦ ?_
  rcases h with h | h
  · linarith [hmem.2, h'.1]
  · linarith [hmem.1, h'.2]

/-- Against a vector bounded by `M`, the Walsh-type functions of `[a, a + ℓ)` have inner products
at most `M √ℓ`. -/
theorem abs_inner_walshVec_le (ha : 0 ≤ a) (hℓ : 0 < ℓ) (h1 : a + ℓ ≤ 1) (m : ℕ)
    {g : Lp ℝ 2 μ} {M : ℝ} (hg : BoundedBy M g) :
    |inner ℝ (walshVec a ℓ m) g| ≤ M * Real.sqrt ℓ := by
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓ
  rw [inner_walshVec ha hℓ h1, abs_mul, abs_of_pos (inv_pos.2 hs)]
  have hI : ‖∫ x in a..(a + ℓ), walsh ℓ m (x - a) * g x‖ ≤ M * |a + ℓ - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (0 : ℝ) 1 → |g x| ≤ M :=
      (ae_restrict_iff' measurableSet_Icc).1 hg
    filter_upwards [h2] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_walsh_le _ _ _)).trans
      (hx ⟨ha.trans hmem.1.le, hmem.2.trans h1⟩)
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hℓ] at hI
  calc (Real.sqrt ℓ)⁻¹ * |∫ x in a..(a + ℓ), walsh ℓ m (x - a) * g x|
      ≤ (Real.sqrt ℓ)⁻¹ * (M * ℓ) := mul_le_mul_of_nonneg_left hI (inv_pos.2 hs).le
    _ = M * Real.sqrt ℓ := by
      have hℓ' : M * ℓ = M * Real.sqrt ℓ * Real.sqrt ℓ := by
        rw [mul_assoc, Real.mul_self_sqrt hℓ.le]
      rw [hℓ']
      field_simp

/- ### The pool (step K2) -/

/-- The pool: the Walsh-type system of `[0, 2 / 3)`, bounded by `√(3 / 2)`. -/
noncomputable def pool (j : ℕ) : Lp ℝ 2 μ := walshVec 0 (2 / 3) j

theorem orthonormal_pool : Orthonormal ℝ pool :=
  orthonormal_walshVec le_rfl (by norm_num) (by norm_num)

theorem ae_abs_pool_le (j : ℕ) : ∀ᵐ x ∂μ, |pool j x| ≤ (Real.sqrt (2 / 3))⁻¹ :=
  ae_abs_walshVec_le 0 (2 / 3) j

/-- Completeness of the pool on `[0, 2 / 3)`: a vector orthogonal to it vanishes almost
everywhere on `(0, 2 / 3)`. -/
theorem ae_eq_zero_of_forall_inner_pool (g : Lp ℝ 2 μ) (hg : ∀ j, inner ℝ (pool j) g = 0) :
    ∀ᵐ x ∂μ, x ∈ Ioo 0 (2 / 3 : ℝ) → g x = 0 := by
  simpa using ae_eq_zero_of_forall_inner_walshVec le_rfl (by norm_num) (by norm_num) g hg

/- ### The cells `J_p = [cellStart p, cellStart (p + 1))` of `[2 / 3, 1)` (step K3) -/

/-- Left end of the `p`-th cell: `1 - 4^{-p} / 3`. -/
noncomputable def cellStart (p : ℕ) : ℝ := 1 - (1 / 4) ^ p / 3

/-- Length of the `p`-th cell: `4^{-(p + 1)}`. -/
noncomputable def cellLen (p : ℕ) : ℝ := (1 / 4) ^ (p + 1)

theorem cellLen_pos (p : ℕ) : 0 < cellLen p := by unfold cellLen; positivity

theorem cellStart_add_cellLen (p : ℕ) : cellStart p + cellLen p = cellStart (p + 1) := by
  unfold cellStart cellLen; rw [pow_succ]; ring

theorem two_thirds_le_cellStart (p : ℕ) : 2 / 3 ≤ cellStart p := by
  unfold cellStart
  have : (1 / 4 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem cellStart_nonneg (p : ℕ) : 0 ≤ cellStart p := by linarith [two_thirds_le_cellStart p]

theorem cellStart_lt_one (p : ℕ) : cellStart p < 1 := by
  unfold cellStart
  have : 0 < (1 / 4 : ℝ) ^ p := by positivity
  linarith

theorem cellStart_add_cellLen_le_one (p : ℕ) : cellStart p + cellLen p ≤ 1 := by
  rw [cellStart_add_cellLen]; exact (cellStart_lt_one _).le

theorem cellStart_mono : Monotone cellStart := by
  refine monotone_nat_of_le_succ fun p ↦ ?_
  rw [← cellStart_add_cellLen]; linarith [cellLen_pos p]

theorem sqrt_cellLen (p : ℕ) : Real.sqrt (cellLen p) = (1 / 2) ^ (p + 1) := by
  rw [cellLen, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, pow_mul',
    Real.sqrt_sq (by positivity)]

/-- The Walsh-type system of the `p`-th cell. -/
noncomputable def cellVec (p m : ℕ) : Lp ℝ 2 μ := walshVec (cellStart p) (cellLen p) m

theorem ae_abs_cellVec_le (p m : ℕ) : ∀ᵐ x ∂μ, |cellVec p m x| ≤ 2 ^ (p + 1) := by
  have := ae_abs_walshVec_le (cellStart p) (cellLen p) m
  rwa [sqrt_cellLen, ← inv_pow, one_div, inv_inv] at this

theorem abs_inner_cellVec_le (p m : ℕ) {g : Lp ℝ 2 μ} {M : ℝ} (hg : BoundedBy M g) :
    |inner ℝ (cellVec p m) g| ≤ M * (1 / 2) ^ (p + 1) := by
  rw [← sqrt_cellLen]
  exact abs_inner_walshVec_le (cellStart_nonneg p) (cellLen_pos p)
    (cellStart_add_cellLen_le_one p) m hg

theorem inner_cellVec_cellVec_of_ne {p p' : ℕ} (h : p ≠ p') (m m' : ℕ) :
    inner ℝ (cellVec p m) (cellVec p' m') = 0 := by
  refine inner_walshVec_walshVec_of_disjoint (cellStart_nonneg p) (cellLen_pos p)
    (cellStart_add_cellLen_le_one p) ?_ m m'
  rcases h.lt_or_gt with h | h
  · left; rw [cellStart_add_cellLen]; exact cellStart_mono (Nat.succ_le_of_lt h)
  · right; rw [cellStart_add_cellLen]; exact cellStart_mono (Nat.succ_le_of_lt h)

/-- All cells together: an orthonormal family indexed by `(p, m)`. -/
theorem orthonormal_cellVec : Orthonormal ℝ fun q : ℕ × ℕ ↦ cellVec q.1 q.2 := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨p, m⟩ ⟨p', m'⟩
  by_cases hp : p = p'
  · subst hp
    have := orthonormal_iff_ite.1 (orthonormal_walshVec (cellStart_nonneg p) (cellLen_pos p)
      (cellStart_add_cellLen_le_one p)) m m'
    simpa [cellVec] using this
  · simp [inner_cellVec_cellVec_of_ne hp, hp]

theorem inner_pool_cellVec (j p m : ℕ) : inner ℝ (pool j) (cellVec p m) = 0 :=
  inner_walshVec_walshVec_of_disjoint le_rfl (by norm_num) (by norm_num)
    (Or.inl (by linarith [two_thirds_le_cellStart p])) j m

/-- On each cell, a vector orthogonal to the non-constant Walsh-type functions is constant. -/
theorem exists_ae_eq_const_of_inner_cellVec (p : ℕ) (g : Lp ℝ 2 μ)
    (hg : ∀ m, m ≠ 0 → inner ℝ (cellVec p m) g = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ Ioo (cellStart p) (cellStart (p + 1)) → g x = c := by
  rw [← cellStart_add_cellLen]
  exact exists_ae_eq_const_of_inner_walshVec (cellStart_nonneg p) (cellLen_pos p)
    (cellStart_add_cellLen_le_one p) g hg

theorem ae_eq_zero_of_forall_inner_cellVec (p : ℕ) (g : Lp ℝ 2 μ)
    (hg : ∀ m, inner ℝ (cellVec p m) g = 0) :
    ∀ᵐ x ∂μ, x ∈ Ioo (cellStart p) (cellStart (p + 1)) → g x = 0 := by
  rw [← cellStart_add_cellLen]
  exact ae_eq_zero_of_forall_inner_walshVec (cellStart_nonneg p) (cellLen_pos p)
    (cellStart_add_cellLen_le_one p) g hg

/- ### The vectors `g_l` (step K4) -/

/-- Weights `C_i = √2^{-i}` (square-summable). -/
noncomputable def gvecCoef (i : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ i

theorem gvecCoef_succ (i : ℕ) : Real.sqrt 2 * gvecCoef (i + 1) = gvecCoef i := by
  rw [gvecCoef, gvecCoef, pow_succ, ← mul_assoc, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

theorem gvecCoef_ne_zero (i : ℕ) : gvecCoef i ≠ 0 := by unfold gvecCoef; positivity

theorem orthonormal_cellVec_pair (l : ℕ) : Orthonormal ℝ fun i ↦ cellVec (Nat.pair l i) 0 :=
  orthonormal_cellVec.comp (fun i ↦ (Nat.pair l i, 0)) fun _ _ h ↦
    (Nat.pair_eq_pair.1 (congrArg Prod.fst h)).2

theorem summable_gvecCoef_smul (l : ℕ) :
    Summable fun i ↦ gvecCoef i • cellVec (Nat.pair l i) 0 := by
  have h := ((orthonormal_cellVec_pair l).orthogonalFamily.summable_iff_norm_sq_summable
    (fun i ↦ gvecCoef i)).2 ?_
  · simpa [LinearIsometry.toSpanSingleton_apply] using h
  · have : (fun i ↦ ‖gvecCoef i‖ ^ 2) = fun i ↦ (1 / 2 : ℝ) ^ i := by
      ext i
      rw [Real.norm_eq_abs, sq_abs, gvecCoef, ← pow_mul, mul_comm, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    rw [this]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- `g_l = Σ_i C_i u_{(l, i)}`, where `u_p = cellVec p 0`. They lie in the orthogonal complement and
are linearly independent (`gvec_mem_orthogonal`, `linearIndependent_gvec`). -/
noncomputable def gvec (l : ℕ) : Lp ℝ 2 μ := ∑' i, gvecCoef i • cellVec (Nat.pair l i) 0

theorem hasSum_inner_gvec (l : ℕ) (x : Lp ℝ 2 μ) :
    HasSum (fun i ↦ gvecCoef i * inner ℝ x (cellVec (Nat.pair l i) 0)) (inner ℝ x (gvec l)) := by
  have := (innerSL ℝ x).hasSum (summable_gvecCoef_smul l).hasSum
  simp only [innerSL_apply_apply, real_inner_smul_right] at this
  exact this

theorem inner_gvec_eq_zero (l : ℕ) {x : Lp ℝ 2 μ}
    (hx : ∀ i, inner ℝ x (cellVec (Nat.pair l i) 0) = 0) : inner ℝ x (gvec l) = 0 :=
  (hasSum_inner_gvec l x).unique (by simp [hx])

theorem inner_cellVec_gvec (p l : ℕ) :
    inner ℝ (cellVec p 0) (gvec l) =
      if (Nat.unpair p).1 = l then gvecCoef (Nat.unpair p).2 else 0 := by
  classical
  split_ifs with h
  · refine (hasSum_inner_gvec l _).unique ?_
    have hp : p = Nat.pair l (Nat.unpair p).2 := by rw [← h, Nat.pair_unpair]
    have : (fun i ↦ gvecCoef i * inner ℝ (cellVec p 0) (cellVec (Nat.pair l i) 0)) =
        fun i ↦ if i = (Nat.unpair p).2 then gvecCoef (Nat.unpair p).2 else 0 := by
      ext i
      have := orthonormal_iff_ite.1 orthonormal_cellVec (p, 0) (Nat.pair l i, 0)
      simp only at this
      rw [this]
      by_cases hi : i = (Nat.unpair p).2
      · subst hi; simp [← hp]
      · have : p ≠ Nat.pair l i := fun h' ↦ hi (by rw [h', Nat.unpair_pair])
        simp [this, hi]
    rw [this]; exact hasSum_ite_eq _ _
  · refine inner_gvec_eq_zero l fun i ↦ inner_cellVec_cellVec_of_ne ?_ 0 0
    rintro rfl; exact h (by rw [Nat.unpair_pair])

theorem inner_cellVec_succ_gvec (p m l : ℕ) : inner ℝ (cellVec p (m + 1)) (gvec l) = 0 := by
  refine inner_gvec_eq_zero l fun i ↦ ?_
  have := orthonormal_iff_ite.1 orthonormal_cellVec (p, m + 1) (Nat.pair l i, 0)
  simpa using this

theorem inner_pool_gvec (j l : ℕ) : inner ℝ (pool j) (gvec l) = 0 :=
  inner_gvec_eq_zero l fun _ ↦ inner_pool_cellVec _ _ _

/- ### The vectors `v_{l, i}` (step K5) -/

/-- `v_{l, i} = u_{(l, i)} - √2 u_{(l, i + 1)}`, orthogonal to `g_l`. -/
noncomputable def vvec (l i : ℕ) : Lp ℝ 2 μ :=
  cellVec (Nat.pair l i) 0 - Real.sqrt 2 • cellVec (Nat.pair l (i + 1)) 0

theorem inner_vvec_gvec (l i l' : ℕ) : inner ℝ (vvec l i) (gvec l') = 0 := by
  rw [vvec, inner_sub_left, real_inner_smul_left, inner_cellVec_gvec, inner_cellVec_gvec]
  simp only [Nat.unpair_pair]
  split_ifs
  · rw [gvecCoef_succ, sub_self]
  · simp


theorem cellVec_mem_aeBoundedSubmodule (p m : ℕ) : cellVec p m ∈ Lp.aeBoundedSubmodule 2 μ :=
  ⟨_, ae_abs_cellVec_le p m⟩

theorem vvec_mem_aeBoundedSubmodule (l i : ℕ) : vvec l i ∈ Lp.aeBoundedSubmodule 2 μ :=
  sub_mem (cellVec_mem_aeBoundedSubmodule _ _)
    (Submodule.smul_mem _ _ (cellVec_mem_aeBoundedSubmodule _ _))

theorem inner_cellVec_succ_vvec (p m l i : ℕ) : inner ℝ (cellVec p (m + 1)) (vvec l i) = 0 := by
  have h := fun q ↦ orthonormal_iff_ite.1 orthonormal_cellVec (p, m + 1) (q, 0)
  simp only [Prod.mk.injEq, Nat.add_one_ne_zero, and_false, if_false] at h
  rw [vvec, inner_sub_right, real_inner_smul_right, h, h, mul_zero, sub_zero]

theorem inner_pool_vvec (j l i : ℕ) : inner ℝ (pool j) (vvec l i) = 0 := by
  rw [vvec, inner_sub_right, real_inner_smul_right, inner_pool_cellVec, inner_pool_cellVec,
    mul_zero, sub_zero]

/-- The vectors `v_{l, i}` in one sequence, through `Nat.unpair`. -/
noncomputable def vflat (q : ℕ) : Lp ℝ 2 μ := vvec (Nat.unpair q).1 (Nat.unpair q).2

theorem vvec_eq_vflat (l i : ℕ) : vvec l i = vflat (Nat.pair l i) := by
  rw [vflat, Nat.unpair_pair]

/-- The second family `E2`: the nonzero vectors of the Gram–Schmidt process applied to `vflat`. -/
noncomputable def famTwo (q : {q | gramSchmidtNormed ℝ vflat q ≠ 0}) : Lp ℝ 2 μ :=
  gramSchmidtNormed ℝ vflat q

theorem orthonormal_famTwo : Orthonormal ℝ famTwo := gramSchmidtNormed_orthonormal' vflat

theorem span_famTwo : Submodule.span ℝ (range famTwo) = Submodule.span ℝ (range vflat) := by
  rw [← span_gramSchmidt ℝ vflat, ← span_gramSchmidtNormed_range]
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨q, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    by_cases h : gramSchmidtNormed ℝ vflat q = 0
    · rw [h]; exact zero_mem _
    · exact Submodule.subset_span ⟨⟨q, h⟩, rfl⟩

theorem span_vflat_le_aeBoundedSubmodule :
    Submodule.span ℝ (range vflat) ≤ Lp.aeBoundedSubmodule 2 μ := by
  rw [Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  exact vvec_mem_aeBoundedSubmodule _ _

/-- A vector orthogonal to every `v_{l, i}` is orthogonal to their span. -/
theorem inner_eq_zero_of_mem_span_vflat {x y : Lp ℝ 2 μ} (hx : ∀ l i, inner ℝ (vvec l i) y = 0)
    (hy : x ∈ Submodule.span ℝ (range vflat)) : inner ℝ x y = 0 :=
  Submodule.inner_right_of_mem_orthogonal hy
    (Submodule.mem_orthogonal_span_iff.2 (by rintro _ ⟨q, rfl⟩; exact hx _ _))

theorem famTwo_mem_span (q : {q | gramSchmidtNormed ℝ vflat q ≠ 0}) :
    famTwo q ∈ Submodule.span ℝ (range vflat) :=
  span_famTwo ▸ Submodule.subset_span ⟨q, rfl⟩

/-- The first family `E1`: the non-constant Walsh-type functions of all cells. -/
noncomputable def famOne (q : ℕ × ℕ) : Lp ℝ 2 μ := cellVec q.1 (q.2 + 1)

theorem orthonormal_famOne : Orthonormal ℝ famOne := by
  have hinj : Function.Injective fun q : ℕ × ℕ ↦ (q.1, q.2 + 1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simp only; omega)
  have h : famOne = (fun q : ℕ × ℕ ↦ cellVec q.1 q.2) ∘ fun q ↦ (q.1, q.2 + 1) := rfl
  rw [h]
  exact orthonormal_cellVec.comp _ hinj

/-- The unbounded-norm family `e = E1 ⊕ E2` fed to Kazarian's packets. -/
noncomputable def famE : (ℕ × ℕ) ⊕ {q | gramSchmidtNormed ℝ vflat q ≠ 0} → Lp ℝ 2 μ :=
  Sum.elim famOne famTwo

theorem orthonormal_famE : Orthonormal ℝ famE :=
  orthonormal_famOne.sum_elim orthonormal_famTwo fun q q' ↦ by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_span_vflat (fun l i ↦ by
      rw [real_inner_comm]; exact inner_cellVec_succ_vvec _ _ _ _) (famTwo_mem_span q')

theorem inner_famE_pool (n : (ℕ × ℕ) ⊕ {q | gramSchmidtNormed ℝ vflat q ≠ 0}) (j : ℕ) :
    inner ℝ (famE n) (pool j) = 0 := by
  rcases n with q | q
  · rw [famE, Sum.elim_inl, famOne, real_inner_comm]; exact inner_pool_cellVec _ _ _
  · exact inner_eq_zero_of_mem_span_vflat (fun l i ↦ by
      rw [real_inner_comm]; exact inner_pool_vvec _ _ _) (famTwo_mem_span q)

theorem famE_bounded (n : (ℕ × ℕ) ⊕ {q | gramSchmidtNormed ℝ vflat q ≠ 0}) :
    ∃ A, ∀ᵐ x ∂μ, |famE n x| ≤ A := by
  rcases n with q | q
  · exact cellVec_mem_aeBoundedSubmodule _ _
  · exact span_vflat_le_aeBoundedSubmodule (famTwo_mem_span q)

theorem span_famE : Submodule.span ℝ (range famE) =
    Submodule.span ℝ (range famOne) ⊔ Submodule.span ℝ (range vflat) := by
  rw [famE, Set.Sum.elim_range, Submodule.span_union, span_famTwo]

/- ### The orthogonal complement (step K6) -/

/-- The complement of the span of `e` and the pool, described by three families of conditions. -/
theorem mem_orthogonal_span_famE_pool_iff {x : Lp ℝ 2 μ} :
    x ∈ (Submodule.span ℝ (range famE ∪ range pool))ᗮ ↔
      (∀ j, inner ℝ (pool j) x = 0) ∧ (∀ p m, inner ℝ (cellVec p (m + 1)) x = 0) ∧
        ∀ l i, inner ℝ (vvec l i) x = 0 := by
  constructor
  · intro hx
    have h := Submodule.mem_orthogonal_span_iff.1 hx
    refine ⟨fun j ↦ h _ (Or.inr ⟨j, rfl⟩), fun p m ↦ h _ (Or.inl ⟨Sum.inl (p, m), rfl⟩),
      fun l i ↦ ?_⟩
    have hmem : vvec l i ∈ Submodule.span ℝ (range famTwo) := by
      rw [span_famTwo, vvec_eq_vflat]; exact Submodule.subset_span ⟨_, rfl⟩
    have hle : Submodule.span ℝ (range famTwo) ≤ Submodule.span ℝ (range famE ∪ range pool) :=
      Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact Or.inl ⟨Sum.inr q, rfl⟩)
    exact Submodule.inner_right_of_mem_orthogonal (hle hmem) hx
  · rintro ⟨h1, h2, h3⟩
    rw [Submodule.mem_orthogonal_span_iff]
    rintro _ (⟨q | q, rfl⟩ | ⟨j, rfl⟩)
    · exact h2 _ _
    · exact inner_eq_zero_of_mem_span_vflat h3 (famTwo_mem_span q)
    · exact h1 j

theorem gvec_mem_orthogonal (l : ℕ) :
    gvec l ∈ (Submodule.span ℝ (range famE ∪ range pool))ᗮ :=
  mem_orthogonal_span_famE_pool_iff.2 ⟨fun j ↦ inner_pool_gvec j l,
    fun p m ↦ inner_cellVec_succ_gvec p m l, fun l' i ↦ inner_vvec_gvec l' i l⟩

theorem linearIndependent_gvec : LinearIndependent ℝ gvec := by
  classical
  rw [linearIndependent_iff']
  intro s c hs l hl
  have h := congrArg (inner ℝ (cellVec (Nat.pair l 0) 0)) hs
  rw [inner_sum, inner_zero_right] at h
  simp only [real_inner_smul_right, inner_cellVec_gvec, Nat.unpair_pair, mul_ite, mul_zero,
    Finset.sum_ite_eq, hl, if_true] at h
  exact (mul_eq_zero.1 h).resolve_right (gvecCoef_ne_zero 0)

/-- The complement is infinite-dimensional: it contains the independent vectors `g_l`. -/
theorem not_finiteDimensional_orthogonal_span_famE_pool :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ (range famE ∪ range pool))ᗮ := by
  intro hfin
  set K := (Submodule.span ℝ (range famE ∪ range pool))ᗮ
  have hli : LinearIndependent ℝ (fun l ↦ (⟨gvec l, gvec_mem_orthogonal l⟩ : K)) :=
    LinearIndependent.of_comp K.subtype linearIndependent_gvec
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

theorem cellStart_zero : cellStart 0 = 2 / 3 := by norm_num [cellStart]

/-- **The complement contains no nonzero bounded vector.** On a bounded `g` in the complement,
`s_p = ⟪u_p, g⟫` satisfies `|s_p| ≤ M 2^{-(p + 1)}` and `s_{(l, 0)} = √2^i s_{(l, i)}`, so
`s_{(l, 0)} = 0`, hence every `s_p = 0` and `g` vanishes on every cell and on the pool's
interval. -/
theorem eq_zero_of_mem_orthogonal_of_boundedBy {g : Lp ℝ 2 μ}
    (hg : g ∈ (Submodule.span ℝ (range famE ∪ range pool))ᗮ) {M : ℝ} (hM : BoundedBy M g) :
    g = 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_orthogonal_span_famE_pool_iff.1 hg
  set s : ℕ → ℝ := fun p ↦ inner ℝ (cellVec p 0) g with hs_def
  have hrec : ∀ l i, s (Nat.pair l i) = Real.sqrt 2 * s (Nat.pair l (i + 1)) := by
    intro l i
    have := h3 l i
    rw [vvec, inner_sub_left, real_inner_smul_left, sub_eq_zero] at this
    exact this
  have hpow : ∀ l i, s (Nat.pair l 0) = Real.sqrt 2 ^ i * s (Nat.pair l i) := by
    intro l i
    induction i with
    | zero => simp
    | succ i ih => rw [ih, hrec, pow_succ, mul_assoc]
  have hbound : ∀ p, |s p| ≤ M * (1 / 2) ^ (p + 1) := fun p ↦ abs_inner_cellVec_le p 0 hM
  have hM0 : 0 ≤ M :=
    (mul_nonneg_iff_of_pos_right (by positivity)).1 ((abs_nonneg _).trans (hbound 0))
  have hs2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hzero0 : ∀ l, s (Nat.pair l 0) = 0 := by
    intro l
    have hle : ∀ i, |s (Nat.pair l 0)| ≤ M / 2 * (Real.sqrt 2 / 2) ^ i := by
      intro i
      rw [hpow l i, abs_mul, abs_of_pos (by positivity)]
      calc Real.sqrt 2 ^ i * |s (Nat.pair l i)|
          ≤ Real.sqrt 2 ^ i * (M * (1 / 2) ^ (Nat.pair l i + 1)) :=
            mul_le_mul_of_nonneg_left (hbound _) (by positivity)
        _ ≤ Real.sqrt 2 ^ i * (M * (1 / 2) ^ (i + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
              (by norm_num) (by norm_num) (by have := Nat.right_le_pair l i; omega)) hM0)
              (by positivity)
        _ = M / 2 * (Real.sqrt 2 / 2) ^ i := by
            simp only [div_pow, one_pow]; field_simp; ring
    have ht : Tendsto (fun i : ℕ ↦ M / 2 * (Real.sqrt 2 / 2) ^ i) atTop (nhds 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := Real.sqrt 2 / 2) (by positivity)
        (by rw [div_lt_one (by norm_num)]; exact hs2)
      simpa using this.const_mul (M / 2)
    exact abs_nonpos_iff.1 (ge_of_tendsto' ht hle)
  have hzero : ∀ p, s p = 0 := by
    intro p
    have := hpow (Nat.unpair p).1 (Nat.unpair p).2
    rw [hzero0, Nat.pair_unpair] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by positivity)
  have hcell : ∀ p, ∀ᵐ x ∂μ, x ∈ Ioo (cellStart p) (cellStart (p + 1)) → g x = 0 := by
    intro p
    refine ae_eq_zero_of_forall_inner_cellVec p g fun m ↦ ?_
    rcases m with _ | m
    · exact hzero p
    · exact h2 p m
  have hpool := ae_eq_zero_of_forall_inner_pool g h1
  have hcells : ∀ᵐ x ∂μ, ∀ p, x ∈ Ioo (cellStart p) (cellStart (p + 1)) → g x = 0 :=
    ae_all_iff.2 hcell
  have hpts : ∀ᵐ x ∂μ, ∀ p, x ≠ cellStart p :=
    ae_all_iff.2 fun p ↦ ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hmem : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hx0 : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hx1 : ∀ᵐ x ∂μ, x ≠ 1 := ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hpool, hcells, hpts, hmem, hx0, hx1] with x hp hc hx hm hne0 hne1
  rw [Pi.zero_apply]
  rcases lt_or_ge x (2 / 3) with hlt | hge
  · exact hp ⟨lt_of_le_of_ne hm.1 (Ne.symm hne0), hlt⟩
  · have hlt1 : x < 1 := lt_of_le_of_ne hm.2 hne1
    have hex : ∃ n, x < cellStart n := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 3 * (1 - x) by linarith)
        (show (1 / 4 : ℝ) < 1 by norm_num)
      exact ⟨n, by unfold cellStart; linarith⟩
    classical
    obtain ⟨n, hn, hmin⟩ : ∃ n, x < cellStart n ∧ ∀ m < n, ¬ x < cellStart m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
    rcases n with _ | k
    · rw [cellStart_zero] at hn; linarith
    · have hk : cellStart k ≤ x := not_lt.1 (hmin k (Nat.lt_succ_self k))
      exact hc k ⟨lt_of_le_of_ne hk (Ne.symm (hx k)), hn⟩

/-- **Kazarian's theorem, `L^∞` form** (a consequence of [Ka90] for `N = ∞`, due to Kashin and
Olevskii according to Kazarian): a uniformly bounded orthonormal sequence in
`L²[0, 1]` whose orthogonal complement is infinite-dimensional and contains no nonzero essentially
bounded function. -/
theorem exists_kazarian :
    ∃ (φ : ℕ → Lp ℝ 2 μ) (M : ℝ), Orthonormal ℝ φ ∧ (∀ n, BoundedBy M (φ n)) ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))ᗮ ∧
      ∀ g ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ∀ M' : ℝ, BoundedBy M' g → g = 0 := by
  obtain ⟨Φ, h1, h2, h3⟩ := BoundedOrthonormal.exists_orthonormal_ae_abs_le_of_countable
    (by positivity : (0 : ℝ) ≤ (Real.sqrt (2 / 3))⁻¹) orthonormal_famE orthonormal_pool
    inner_famE_pool famE_bounded ae_abs_pool_le
  refine ⟨Φ, _, h1, h2, ?_, ?_⟩
  · rw [h3]; exact not_finiteDimensional_orthogonal_span_famE_pool
  · rw [h3]; intro g hg M' hM'; exact eq_zero_of_mem_orthogonal_of_boundedBy hg hM'

end Funktor.ScottishBook86.Kazarian

namespace Funktor.ScottishBook86

/-- The `L^∞` form of Kazarian's theorem [Ka90] recorded in `variants.kazarian`; proof in
`Funktor.ScottishBook86.Kazarian.exists_kazarian`. -/
theorem scottish_book_86.variants.kazarian :
    type_of% _root_.ScottishBook86.scottish_book_86.variants.kazarian :=
  Kazarian.exists_kazarian

example : type_of% scottish_book_86.variants.kazarian =
    type_of% _root_.ScottishBook86.scottish_book_86.variants.kazarian := rfl

end Funktor.ScottishBook86
