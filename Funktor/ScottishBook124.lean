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
import FormalConjectures.ScottishBook.«124»
import FormalConjecturesForMathlib.MeasureTheory.Integral.PhragmenMikusinski

/-!
# Scottish Book Problem 124: proof

Marcinkiewicz's uniqueness question for `∫₀ˣ y(t) f(x - t) dt = 0` with `f(0) ≠ 0`. We prove the
conjecture without Titchmarsh's theorem, by Laplace transforms on `(0, h]`:

* (L1) for `λ ≥ 0`, the convolution of `e^{-λt} y(t) 1_{(0,h]}` and `e^{-λs} f(s) 1_{(0,h]}`
  vanishes on `(0, h]` (that is the hypothesis) and outside `(0, 2h]`, and has absolute value
  `≤ e^{-λh} K ‖y‖₁` on `(h, 2h]`, where `K = sup_{(0,h]} |f|` and `‖y‖₁ = ∫_{(0,h]} |y|`;
  integrating, `|Y(λ) F(λ)| ≤ h e^{-λh} K ‖y‖₁` with `Y = lap h λ y` and `F = lap h λ f`;
* (L2) `λ F(λ) → f(0)` as `λ → ∞` (substitution `s = u / λ` and dominated convergence);
* hence `e^{nh} |Y(n)| = O(n)`, and the lemma of Phragmén–Mikusiński type
  (`PhragmenMikusinski.ae_eq_zero_of_moments`) gives `y = 0` a.e. on `[0, h]` for every `h < 1`;
  letting `h = 1 - 1/(m + 2)` gives `y = 0` a.e. on `[0, 1]`.
-/

namespace Funktor.ScottishBook124

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Convolution

/-- The Laplace transform on `(0, h]`. -/
noncomputable def lap (h lam : ℝ) (u : ℝ → ℝ) : ℝ := ∫ t in Ioc 0 h, Real.exp (-lam * t) * u t

variable {f y : ℝ → ℝ} {h K lam : ℝ}

lemma indicator_mul_indicator (x t : ℝ) :
    (Ioc 0 h).indicator (fun t ↦ Real.exp (-lam * t) * y t) t *
        (Ioc 0 h).indicator (fun t ↦ Real.exp (-lam * t) * f t) (x - t) =
      (Ioc 0 h ∩ Ico (x - h) x).indicator
        (fun t ↦ Real.exp (-lam * x) * (y t * f (x - t))) t := by
  have key : t ∈ Ioc 0 h ∩ Ico (x - h) x ↔ t ∈ Ioc 0 h ∧ x - t ∈ Ioc 0 h := by
    simp only [mem_inter_iff, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨ht, h2, h3⟩; exact ⟨ht, by linarith, by linarith⟩
    · rintro ⟨ht, h2, h3⟩; exact ⟨ht, by linarith, by linarith⟩
  by_cases h1 : t ∈ Ioc 0 h <;> by_cases h2 : x - t ∈ Ioc 0 h
  · rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (key.2 ⟨h1, h2⟩),
      show -lam * x = -lam * t + -lam * (x - t) by ring, Real.exp_add]
    ring
  · rw [indicator_of_notMem h2, indicator_of_notMem (fun h ↦ h2 (key.1 h).2), mul_zero]
  · rw [indicator_of_notMem h1, indicator_of_notMem (fun h ↦ h1 (key.1 h).1), zero_mul]
  · rw [indicator_of_notMem h1, indicator_of_notMem (fun h ↦ h1 (key.1 h).1), zero_mul]

/-- (L1) `|Y(λ) F(λ)| ≤ h e^{-λh} K ‖y‖₁` when the convolution vanishes on `(0, h]`. -/
lemma abs_lap_mul_le (hf : Continuous f) (hK0 : 0 ≤ K) (hK : ∀ s ∈ Ioc 0 h, |f s| ≤ K)
    (hy : IntegrableOn y (Ioc 0 h)) (hz : ∀ x ∈ Ioc 0 h, ∫ t in Ioo 0 x, y t * f (x - t) = 0)
    (hlam : 0 ≤ lam) (hh : 0 ≤ h) :
    |lap h lam y * lap h lam f| ≤
      h * (Real.exp (-lam * h) * (K * ∫ t in Ioc 0 h, |y t|)) := by
  set f₁ := (Ioc 0 h).indicator (fun t ↦ Real.exp (-lam * t) * y t) with hf₁def
  set g₁ := (Ioc 0 h).indicator (fun t ↦ Real.exp (-lam * t) * f t) with hg₁def
  have hyc : IntegrableOn y (Icc 0 h) := by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hy
  have hf₁ : Integrable f₁ := (integrable_indicator_iff measurableSet_Ioc).2
    ((hyc.continuousOn_mul (by fun_prop) isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hg₁ : Integrable g₁ := (integrable_indicator_iff measurableSet_Ioc).2
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
  set C := Real.exp (-lam * h) * (K * ∫ t in Ioc 0 h, |y t|) with hC
  have hC0 : 0 ≤ C := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg hK0 (integral_nonneg fun _ ↦ abs_nonneg _))
  have hconv : ∀ x, (f₁ ⋆[lsmul ℝ ℝ, volume] g₁) x =
      Real.exp (-lam * x) * ∫ t in Ioc 0 h ∩ Ico (x - h) x, y t * f (x - t) := by
    intro x
    rw [convolution_lsmul]
    simp_rw [smul_eq_mul, hf₁def, hg₁def, indicator_mul_indicator,
      integral_indicator (measurableSet_Ioc.inter measurableSet_Ico)]
    exact integral_const_mul _ _
  have hpt : ∀ x, ‖(f₁ ⋆[lsmul ℝ ℝ, volume] g₁) x‖ ≤ (Ioc h (2 * h)).indicator (fun _ ↦ C) x := by
    intro x
    rw [hconv, Real.norm_eq_abs]
    by_cases hx0 : 0 < x
    · by_cases hxh : x ≤ h
      · have hS : Ioc 0 h ∩ Ico (x - h) x = Ioo 0 x := by
          ext t
          simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_Ioo]
          constructor
          · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, h4⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩
        rw [hS, hz x ⟨hx0, hxh⟩, mul_zero, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ hC0) x
      · by_cases hx2 : x ≤ 2 * h
        · rw [indicator_of_mem (show x ∈ Ioc h (2 * h) from ⟨not_le.1 hxh, hx2⟩), abs_mul,
            abs_of_pos (Real.exp_pos _)]
          apply mul_le_mul (Real.exp_le_exp.2 (by nlinarith [not_le.1 hxh])) _ (abs_nonneg _)
            (Real.exp_pos _).le
          have hsub : Ioc 0 h ∩ Ico (x - h) x ⊆ Ioc 0 h := inter_subset_left
          calc |∫ t in Ioc 0 h ∩ Ico (x - h) x, y t * f (x - t)|
              ≤ ∫ t in Ioc 0 h ∩ Ico (x - h) x, K * |y t| := by
                rw [← Real.norm_eq_abs]
                refine norm_integral_le_of_norm_le
                  (((hy.mono_set hsub).abs).const_mul K) ?_
                refine ae_restrict_of_forall_mem (measurableSet_Ioc.inter measurableSet_Ico) ?_
                intro t ht
                rw [Real.norm_eq_abs, abs_mul, mul_comm]
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                exact hK _ ⟨by linarith [ht.2.2], by linarith [ht.2.1]⟩
            _ ≤ ∫ t in Ioc 0 h, K * |y t| :=
                setIntegral_mono_set ((hy.abs).const_mul K)
                  (ae_of_all _ fun t ↦ mul_nonneg hK0 (abs_nonneg _)) (ae_of_all _ hsub)
            _ = K * ∫ t in Ioc 0 h, |y t| := integral_const_mul _ _
        · have hS : Ioc 0 h ∩ Ico (x - h) x = ∅ := by
            ext t
            simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, h2⟩, h3, _⟩
            linarith
          rw [hS, Measure.restrict_empty, integral_zero_measure, mul_zero, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ hC0) x
    · have hS : Ioc 0 h ∩ Ico (x - h) x = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, _, h4⟩
        linarith
      rw [hS, Measure.restrict_empty, integral_zero_measure, mul_zero, abs_zero]
      exact indicator_nonneg (fun _ _ ↦ hC0) x
  have hint := integral_convolution (L := lsmul ℝ ℝ) (μ := volume) (ν := volume) hf₁ hg₁
  have hYF : lap h lam y * lap h lam f = ∫ x, (f₁ ⋆[lsmul ℝ ℝ, volume] g₁) x := by
    rw [hint, lsmul_apply, smul_eq_mul, hf₁def, hg₁def, integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioc]
    rfl
  rw [hYF, ← Real.norm_eq_abs]
  calc ‖∫ x, (f₁ ⋆[lsmul ℝ ℝ, volume] g₁) x‖
      ≤ ∫ x, (Ioc h (2 * h)).indicator (fun _ ↦ C) x :=
        norm_integral_le_of_norm_le
          ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)))
          (ae_of_all _ hpt)
    _ = h * C := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Measure.real,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        ring

/-- The integrand of `F(λ)` on `(0, ∞)`, cut off at `h`. -/
noncomputable def cut (h lam : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (Iic h).indicator (fun t ↦ Real.exp (-lam * t) * f t)

lemma mul_lap_eq (hlam : 0 < lam) :
    lam * lap h lam f = ∫ x in Ioi 0, cut h lam f (lam⁻¹ * x) := by
  rw [integral_comp_mul_left_Ioi (cut h lam f) 0 (inv_pos.2 hlam), mul_zero, inv_inv, smul_eq_mul,
    cut, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rfl

/-- (L2) `λ F(λ) → f(0)` as `λ → ∞`. -/
lemma tendsto_mul_lap (hf : Continuous f) (hh : 0 < h) :
    Tendsto (fun lam ↦ lam * lap h lam f) atTop (𝓝 (f 0)) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 h))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_refl _, hh.le⟩)
  have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 zero_lt_one
  have hlim : Tendsto (fun lam ↦ ∫ x in Ioi 0, cut h lam f (lam⁻¹ * x)) atTop
      (𝓝 (∫ x in Ioi 0, Real.exp (-x) * f 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ K * Real.exp (-x)) ?_ ?_
      (hexp.const_mul K) ?_
    · filter_upwards with lam
      exact ((Measurable.indicator
        (by fun_prop : Continuous fun t ↦ Real.exp (-lam * t) * f t).measurable
        measurableSet_Iic).comp (measurable_const_mul _)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with lam hlam
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      by_cases h1 : lam⁻¹ * x ∈ Iic h
      · rw [cut, indicator_of_mem h1, norm_mul, neg_mul, mul_inv_cancel_left₀ hlam.ne',
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hK _ ⟨(mul_pos (inv_pos.2 hlam) (mem_Ioi.1 hx)).le, h1⟩) (Real.exp_pos _).le
      · rw [cut, indicator_of_notMem h1, norm_zero]
        positivity
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have h0 : Tendsto (fun lam : ℝ ↦ lam⁻¹ * x) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const x
      have h1 : Tendsto (fun lam : ℝ ↦ Real.exp (-x) * f (lam⁻¹ * x)) atTop
          (𝓝 (Real.exp (-x) * f 0)) :=
        tendsto_const_nhds.mul ((hf.tendsto 0).comp h0)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (x / h)] with lam hlam hlx
      have hle : lam⁻¹ * x ≤ h := by
        rw [inv_mul_le_iff₀ hlam]
        rwa [div_le_iff₀ hh] at hlx
      rw [cut, indicator_of_mem (show lam⁻¹ * x ∈ Iic h from hle), neg_mul,
        mul_inv_cancel_left₀ hlam.ne']
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  exact (mul_lap_eq hlam).symm

/-- Assembly on `[0, h]`: `y = 0` a.e. there. -/
lemma ae_eq_zero_Icc (hf : Continuous f) (hf0 : f 0 ≠ 0) (hh : 0 < h)
    (hy : IntegrableOn y (Icc 0 h)) (hz : ∀ x ∈ Ioc 0 h, ∫ t in Ioo 0 x, y t * f (x - t) = 0) :
    y =ᵐ[volume.restrict (Icc 0 h)] 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 h))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_refl _, hh.le⟩)
  have hK' : ∀ s ∈ Ioc 0 h, |f s| ≤ K := fun s hs ↦ hK s (Ioc_subset_Icc_self hs)
  have hyo : IntegrableOn y (Ioc 0 h) := hy.mono_set Ioc_subset_Icc_self
  set B := ∫ t in Ioc 0 h, |y t| with hB
  set c := |f 0| / 2 with hc
  have hc0 : 0 < c := by positivity
  have hL2 := ((tendsto_mul_lap hf hh).comp tendsto_natCast_atTop_atTop).abs
  have hev := hL2.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hf0)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine PhragmenMikusinski.ae_eq_zero_of_moments (M := h * K * B / c) (n₀ := n₀) hh hy
    fun n hn ↦ ?_
  obtain ⟨hn1, hn2⟩ := hn₀ n hn
  simp only [Function.comp_apply] at hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn2
  have hL1 := abs_lap_mul_le hf hK0 hK' hyo hz hnpos.le hh.le (lam := n)
  have hmom : ∫ t in Icc 0 h, Real.exp (n * (h - t)) * y t =
      Real.exp (n * h) * lap h n y := by
    rw [integral_Icc_eq_integral_Ioc, lap, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hmom, abs_mul, abs_of_pos (Real.exp_pos _)]
  -- `|Y| * |F| ≤ h e^{-nh} K B` and `n |F| > c`
  rw [abs_mul] at hL1
  rw [abs_mul, abs_of_pos hnpos] at hn1
  have hF : c < n * |lap h n f| := hn1
  have hFpos : 0 < |lap h n f| := by
    by_contra hne
    have : |lap h n f| = 0 := le_antisymm (not_lt.1 hne) (abs_nonneg _)
    rw [this, mul_zero] at hF
    linarith
  have key : |lap h n y| * c ≤ (h * (Real.exp (-n * h) * (K * B))) * n := by
    calc |lap h n y| * c ≤ |lap h n y| * (n * |lap h n f|) :=
          mul_le_mul_of_nonneg_left hF.le (abs_nonneg _)
      _ = (|lap h n y| * |lap h n f|) * n := by ring
      _ ≤ (h * (Real.exp (-n * h) * (K * B))) * n :=
          mul_le_mul_of_nonneg_right hL1 hnpos.le
  have hexp : Real.exp (n * h) * Real.exp (-n * h) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  calc Real.exp (n * h) * |lap h n y| * c = Real.exp (n * h) * (|lap h n y| * c) := by ring
    _ ≤ Real.exp (n * h) * ((h * (Real.exp (-n * h) * (K * B))) * n) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = (Real.exp (n * h) * Real.exp (-n * h)) * (h * K * B * n) := by ring
    _ = h * K * B * n := by rw [hexp, one_mul]

theorem scottish_book_124 : type_of% ScottishBook124.scottish_book_124 := by
  intro f y hf hf0 hy h
  have hrc : Continuous fun s : Icc (0 : ℝ) 1 ↦ f s := hf.domRestrict
  set f' := IccExtend zero_le_one (fun s : Icc (0 : ℝ) 1 ↦ f s) with hf'
  have hfc : Continuous f' := hrc.Icc_extend'
  have hff : ∀ s ∈ Icc (0 : ℝ) 1, f' s = f s := fun s hs ↦ by
    rw [hf', IccExtend_of_mem _ _ hs]
  have hloc : ∀ T ∈ Ioo (0 : ℝ) 1, y =ᵐ[volume.restrict (Icc 0 T)] 0 := by
    intro T hT
    refine ae_eq_zero_Icc hfc (by rwa [hff 0 ⟨le_rfl, zero_le_one⟩]) hT.1
      (hy.mono_set (Icc_subset_Icc le_rfl hT.2.le)) fun x hx ↦ ?_
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hx.2 hT.2⟩
    have := h x hx1
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo] at this
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans this
    rw [hff _ ⟨by linarith [ht.2], by linarith [ht.1, hx1.2]⟩]
  have hall : ∀ m : ℕ, ∀ᵐ x, x ∈ Icc (0 : ℝ) (1 - 1 / (m + 2)) → y x = 0 := by
    intro m
    have hm : (1 : ℝ) / (m + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hm0 : (0 : ℝ) < 1 / (m + 2) := by positivity
    exact (ae_restrict_iff' measurableSet_Icc).1 (hloc _ ⟨by linarith, by linarith⟩)
  have h1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_all_iff.2 hall, h1] with x hx hx1 hxI
  have hlt : x < 1 := lt_of_le_of_ne hxI.2 hx1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - x))
  have h1x : 0 < 1 - x := by linarith
  have : (1 : ℝ) / (m + 2) ≤ 1 - x := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ h1x] at hm
    nlinarith
  exact hx m ⟨hxI.1, by linarith⟩

end Funktor.ScottishBook124
