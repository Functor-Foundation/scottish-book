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

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# A lemma of Phragmén–Mikusiński type

`PhragmenMikusinski.ae_eq_zero_of_moments`: if `ψ` is integrable on `[0, T]` (`0 < T`) and the
exponential moments `∫₀ᵀ e^{n(T - t)} ψ(t) dt` are `O(n)` for all large natural `n`, then `ψ = 0`
almost everywhere on `[0, T]`.

For `x < T` the test functions `testFun n x t = 1 - exp(-e^{n(x - t)})` take values in `[0, 1]` and
tend pointwise (for `t ≠ x`) to the indicator of `t < x`, so `∫ ψ · testFun n x → ∫₀ˣ ψ` by
dominated convergence. Expanding `1 - e^{-w}` in its power series and integrating term by term,
`|∫ ψ · testFun n x| ≤ M n w e^w` for `n ≥ n₀`, with `w = e^{-n(T - x)}`, which tends to `0`.
Hence `∫₀ˣ ψ = 0` for all `x ∈ (0, T)`, and `ψ = 0` a.e. by Lebesgue's differentiation theorem.

## Main statements

* `ae_eq_zero_of_forall_intervalIntegral_eq_zero`: a function on `[a, b]` with vanishing
  integrals `∫ₐˣ f` for `x ∈ (a, b)` is zero almost everywhere on `[a, b]` (any complete
  real normed space).
* `PhragmenMikusinski.hasSum_term`, `integral_norm_term_le`, `norm_integral_term_le`: the
  expansion of `ψ · testFun n x` in exponential moments and the two bounds on its terms.
* `PhragmenMikusinski.tendsto_integral_mul_testFun`: the dominated convergence step, using
  `continuous_testFun`, `abs_mul_testFun_le` and the pointwise limits `tendsto_testFun_of_lt`,
  `tendsto_testFun_of_gt` of the test functions.
* `PhragmenMikusinski.ae_eq_zero_of_moments`: the lemma itself.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

section IntervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If all integrals `∫ t in a..x, f t` with `x ∈ (a, b)` vanish, then `f = 0` almost everywhere
on `[a, b]` (Lebesgue's differentiation theorem). -/
theorem ae_eq_zero_of_forall_intervalIntegral_eq_zero {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Ioo a b, ∫ t in a..x, f t = 0) :
    f =ᵐ[volume.restrict (Icc a b)] 0 := by
  have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hf.ae_hasDerivAt_integral, ha, hb] with x hx hxa hxb hxI
  have hxo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
  have h1 := hx (by rwa [uIcc_of_le hab]) a (by simp [hab])
  have h2 : HasDerivAt (fun x ↦ ∫ t in a..x, f t) 0 x := by
    apply (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hxo.1 hxo.2] with z hz
    exact h z hz
  simpa using h1.unique h2

end IntervalIntegral

namespace PhragmenMikusinski

lemma hasSum_exp (w : ℝ) : HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℝ)) (Real.exp w) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp w

lemma hasSum_exp_sub_one (w : ℝ) :
    HasSum (fun k : ℕ ↦ w ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp w - 1) := by
  simpa using (hasSum_nat_add_iff' 1).2 (hasSum_exp w)

/-- The coefficients of the power series `1 - e^{-w} = ∑ₖ (-1)ᵏ w^{k+1} / (k + 1)!`. -/
noncomputable def coeff (w : ℝ) (k : ℕ) : ℝ := (-1) ^ k * w ^ (k + 1) / ((k + 1).factorial : ℝ)

lemma hasSum_coeff (w : ℝ) : HasSum (coeff w) (1 - Real.exp (-w)) := by
  have e : coeff w = fun k ↦ -((-w) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    funext k
    rw [coeff, neg_pow w (k + 1)]
    ring
  rw [e, show 1 - Real.exp (-w) = -(Real.exp (-w) - 1) by ring]
  exact (hasSum_exp_sub_one (-w)).neg

lemma abs_coeff {w : ℝ} (hw : 0 ≤ w) (k : ℕ) :
    |coeff w k| = w ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  simp only [coeff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hw, Nat.abs_cast]

/-- The test functions `1 - exp(-e^{n(x - t)})`, close to the indicator of `t < x`. -/
noncomputable def testFun (n : ℕ) (x t : ℝ) : ℝ := 1 - Real.exp (-Real.exp (n * (x - t)))

lemma testFun_nonneg (n : ℕ) (x t : ℝ) : 0 ≤ testFun n x t := by
  have : Real.exp (-Real.exp (n * (x - t))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (n * (x - t))])
  unfold testFun
  linarith

lemma testFun_le_one (n : ℕ) (x t : ℝ) : testFun n x t ≤ 1 := by
  unfold testFun
  linarith [Real.exp_pos (-Real.exp (n * (x - t)))]

lemma exp_pow_eq (n k : ℕ) (x t T : ℝ) :
    Real.exp (n * (x - t)) ^ (k + 1) =
      Real.exp (-(n * (T - x))) ^ (k + 1) * Real.exp (((k + 1) * n : ℕ) * (T - t)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

variable {ψ : ℝ → ℝ} {T M : ℝ} {n₀ : ℕ}

/-- The `k`-th term of the expansion of `ψ(t) · testFun n x t` in exponential moments. -/
noncomputable def term (ψ : ℝ → ℝ) (n : ℕ) (x T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  coeff (Real.exp (-(n * (T - x)))) k * (Real.exp (((k + 1) * n : ℕ) * (T - t)) * ψ t)

lemma hasSum_term (ψ : ℝ → ℝ) (n : ℕ) (x T t : ℝ) :
    HasSum (fun k ↦ term ψ n x T k t) (ψ t * testFun n x t) := by
  have e : (fun k ↦ term ψ n x T k t) = fun k ↦ ψ t * coeff (Real.exp (n * (x - t))) k := by
    funext k
    simp only [term, coeff, exp_pow_eq n k x t T]
    ring
  rw [e, testFun]
  exact (hasSum_coeff _).mul_left (ψ t)

lemma integrableOn_term (hψ : IntegrableOn ψ (Icc 0 T)) (n : ℕ) (x : ℝ) (k : ℕ) :
    IntegrableOn (term ψ n x T k) (Icc 0 T) :=
  (hψ.continuousOn_mul (by fun_prop) isCompact_Icc).const_mul _

/-- An `L¹` bound for each term, summable in `k`. -/
lemma integral_norm_term_le (hψ : IntegrableOn ψ (Icc 0 T)) (n : ℕ) (x : ℝ) (k : ℕ) :
    ∫ t in Icc 0 T, ‖term ψ n x T k t‖ ≤
      (∫ t in Icc 0 T, |ψ t|) * (Real.exp (n * x) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  set w := Real.exp (-(n * (T - x)))
  have hpt : ∀ t ∈ Icc 0 T, ‖term ψ n x T k t‖ ≤
      (Real.exp (n * x) ^ (k + 1) / ((k + 1).factorial : ℝ)) * |ψ t| := by
    intro t ht
    rw [Real.norm_eq_abs, term, abs_mul, abs_mul, abs_coeff (Real.exp_pos _).le,
      abs_of_pos (Real.exp_pos _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [show Real.exp (n * x) ^ (k + 1) = w ^ (k + 1) * Real.exp (((k + 1) * n : ℕ) * (T - 0)) by
      simpa using exp_pow_eq n k x 0 T, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (Nat.cast_nonneg _))
  calc ∫ t in Icc 0 T, ‖term ψ n x T k t‖
      ≤ ∫ t in Icc 0 T, (Real.exp (n * x) ^ (k + 1) / ((k + 1).factorial : ℝ)) * |ψ t| :=
        setIntegral_mono_on (integrableOn_term hψ n x k).norm (hψ.abs.const_mul _)
          measurableSet_Icc hpt
    _ = _ := by rw [integral_const_mul, mul_comm]

/-- The bound on the integral of each term coming from the moment hypothesis. -/
lemma norm_integral_term_le {n : ℕ} (hn0 : n₀ ≤ n)
    (hM : ∀ m : ℕ, n₀ ≤ m → |∫ t in Icc 0 T, Real.exp (m * (T - t)) * ψ t| ≤ M * m)
    (x : ℝ) (k : ℕ) :
    ‖∫ t in Icc 0 T, term ψ n x T k t‖ ≤
      M * n * Real.exp (-(n * (T - x))) *
        (Real.exp (-(n * (T - x))) ^ k / (k.factorial : ℝ)) := by
  set w := Real.exp (-(n * (T - x)))
  have hm := hM ((k + 1) * n) (le_trans hn0 (Nat.le_mul_of_pos_left n k.succ_pos))
  simp only [term, Real.norm_eq_abs, integral_const_mul, abs_mul, abs_coeff (Real.exp_pos _).le]
  calc w ^ (k + 1) / ((k + 1).factorial : ℝ) *
        |∫ t in Icc 0 T, Real.exp (((k + 1) * n : ℕ) * (T - t)) * ψ t|
      ≤ w ^ (k + 1) / ((k + 1).factorial : ℝ) * (M * ((k + 1) * n : ℕ)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = M * n * w * (w ^ k / (k.factorial : ℝ)) := by
        simp only [Nat.factorial_succ]
        push_cast
        field_simp
        ring

/-- The term-by-term estimate: `|∫ ψ · testFun n x| ≤ M n w e^w` with `w = e^{-n(T - x)}`. -/
lemma abs_integral_mul_testFun_le (hψ : IntegrableOn ψ (Icc 0 T)) {n : ℕ} (hn0 : n₀ ≤ n)
    (hM : ∀ m : ℕ, n₀ ≤ m → |∫ t in Icc 0 T, Real.exp (m * (T - t)) * ψ t| ≤ M * m) (x : ℝ) :
    |∫ t in Icc 0 T, ψ t * testFun n x t| ≤
      M * n * Real.exp (-(n * (T - x))) * Real.exp (Real.exp (-(n * (T - x)))) := by
  have hsumm : Summable fun k ↦ ∫ t in Icc 0 T, ‖term ψ n x T k t‖ :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (integral_norm_term_le hψ n x) ((hasSum_exp_sub_one _).summable.mul_left _)
  have hHS := hasSum_integral_of_summable_integral_norm (integrableOn_term hψ n x) hsumm
  rw [show (fun t ↦ ∑' k, term ψ n x T k t) = fun t ↦ ψ t * testFun n x t from
    funext fun t ↦ (hasSum_term ψ n x T t).tsum_eq] at hHS
  rw [← Real.norm_eq_abs]
  exact hHS.norm_le_of_bounded ((hasSum_exp _).mul_left _) (norm_integral_term_le hn0 hM x)

/-- `testFun n x` is continuous. -/
lemma continuous_testFun (n : ℕ) (x : ℝ) : Continuous (testFun n x) := by
  unfold testFun
  fun_prop

/-- Multiplying by `testFun n x t ∈ [0, 1]` does not increase the absolute value. -/
lemma abs_mul_testFun_le (ψ : ℝ → ℝ) (n : ℕ) (x t : ℝ) : |ψ t * testFun n x t| ≤ |ψ t| := by
  rw [abs_mul, abs_of_nonneg (testFun_nonneg n x t)]
  exact mul_le_of_le_one_right (abs_nonneg _) (testFun_le_one n x t)

/-- For `t < x`, `testFun n x t = 1 - exp(-e^{n(x - t)})` tends to `1`. -/
lemma tendsto_testFun_of_lt {x t : ℝ} (h : t < x) :
    Tendsto (fun n : ℕ ↦ testFun n x t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (x - t)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp h1)
  simpa [testFun, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2

/-- For `x < t`, `testFun n x t = 1 - exp(-e^{-n(t - x)})` tends to `0`. -/
lemma tendsto_testFun_of_gt {x t : ℝ} (h : x < t) :
    Tendsto (fun n : ℕ ↦ testFun n x t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (t - x)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h)
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 : Tendsto (fun n : ℕ ↦ Real.exp (-Real.exp (-((n : ℝ) * (t - x))))) atTop
      (𝓝 (Real.exp (-0))) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto 0).comp h2
  have e : ∀ n : ℕ, -((n : ℝ) * (t - x)) = n * (x - t) := fun n ↦ by ring
  simpa [testFun, Function.comp_def, e] using (tendsto_const_nhds (x := (1 : ℝ))).sub h3

lemma tendsto_integral_mul_testFun (hψ : IntegrableOn ψ (Icc 0 T)) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t in Icc 0 T, ψ t * testFun n x t) atTop
      (𝓝 (∫ t in Icc 0 T, (Iio x).indicator ψ t)) := by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ |ψ t|) (fun n ↦ ?_)
    (Integrable.abs hψ) (fun n ↦ ae_of_all _ fun t ↦ abs_mul_testFun_le ψ n x t) ?_
  · exact hψ.aestronglyMeasurable.mul (continuous_testFun n x).aestronglyMeasurable
  have hx : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hx] with t ht
  rcases ht.lt_or_gt with h | h
  · simpa [indicator_of_mem (show t ∈ Iio x from h)] using
      (tendsto_testFun_of_lt h).const_mul (ψ t)
  · simpa [indicator_of_notMem (show t ∉ Iio x from not_lt.2 h.le)] using
      (tendsto_testFun_of_gt h).const_mul (ψ t)

lemma tendsto_bound {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ M * n * Real.exp (-(n * a)) * Real.exp (Real.exp (-(n * a)))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ha
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1).div_const a
  have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h4 := ((Real.continuous_exp.tendsto 0).comp h3)
  have h5 := (h2.const_mul M).mul h4
  simp only [zero_div, mul_zero, zero_mul] at h5
  refine h5.congr fun n ↦ ?_
  simp only [Function.comp_apply, pow_one]
  field_simp

/-- If `∫ e^{n(T - t)} ψ(t) dt = O(n)`, then `∫_{[0, T] ∩ (-∞, x)} ψ = 0` for every
`x < T`. -/
lemma integral_indicator_eq_zero (hψ : IntegrableOn ψ (Icc 0 T))
    (hM : ∀ m : ℕ, n₀ ≤ m → |∫ t in Icc 0 T, Real.exp (m * (T - t)) * ψ t| ≤ M * m) {x : ℝ}
    (hx : x < T) : ∫ t in Icc 0 T, (Iio x).indicator ψ t = 0 := by
  have hlim := tendsto_integral_mul_testFun hψ x
  have h0 : Tendsto (fun n : ℕ ↦ ∫ t in Icc 0 T, ψ t * testFun n x t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_bound (M := M) (sub_pos.2 hx))
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [Real.norm_eq_abs]
    exact abs_integral_mul_testFun_le hψ hn hM x
  exact tendsto_nhds_unique hlim h0

/-- **Lemma of Phragmén–Mikusiński type.** If `ψ` is integrable on `[0, T]` and the exponential
moments `∫₀ᵀ e^{n(T - t)} ψ(t) dt` grow at most linearly in `n`, then `ψ = 0` almost everywhere on
`[0, T]`. -/
theorem ae_eq_zero_of_moments (hT : 0 < T) (hψ : IntegrableOn ψ (Icc 0 T))
    (hM : ∀ m : ℕ, n₀ ≤ m → |∫ t in Icc 0 T, Real.exp (m * (T - t)) * ψ t| ≤ M * m) :
    ψ =ᵐ[volume.restrict (Icc 0 T)] 0 := by
  have hprim : ∀ x ∈ Ioo 0 T, ∫ t in (0 : ℝ)..x, ψ t = 0 := by
    intro x hx
    have h := integral_indicator_eq_zero hψ hM hx.2
    rw [setIntegral_indicator measurableSet_Iio,
      show Icc 0 T ∩ Iio x = Ico 0 x by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [hx.2]⟩, h3⟩] at h
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_Ico_eq_integral_Ioc]
    exact h
  exact ae_eq_zero_of_forall_intervalIntegral_eq_zero hT.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hψ) hprim

end PhragmenMikusinski

end
