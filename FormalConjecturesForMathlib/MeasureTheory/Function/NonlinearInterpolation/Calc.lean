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

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-variable power integrals

Lower-integral versions of `∫₀^s t^r dt` and `∫_s^∞ t^r dt`, and the two pointwise integrals that
appear after Tonelli in the Marcinkiewicz-type argument of `Basic.lean`. The second of these,
`lintegral_small`, is split at `t = s` into `lintegral_Ioc_min_rpow` and `lintegral_Ioi_min_rpow`.
-/

@[expose] public section

open MeasureTheory Set

namespace MeasureTheory.NonlinearInterpolation.Calc

lemma lintegral_Ioc_rpow {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : -1 < r) :
    ∫⁻ t in Ioc 0 s, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (s ^ (r + 1) / (r + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le hs, integral_rpow (Or.inl hr),
      Real.zero_rpow (by linarith), sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

lemma lintegral_Ioi_rpow {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : r < -1) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (-s ^ (r + 1) / (r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hr hs),
    integral_Ioi_rpow_of_lt hr hs]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (hs.trans ht).le _

/-- The integral coming from the large part `x - clamp x`: for `0 < b < g` and `s ≥ 0`,
`∫_{t > 0} 1{t < s} s^b t^(-b) t^(g-1) dt = s^g / (g - b)`. -/
lemma lintegral_large {s b g : ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hbg : b < g) :
    ∫⁻ t in Ioi 0, (Iio s).indicator (fun _ ↦ ENNReal.ofReal (s ^ b)) t *
        ENNReal.ofReal (t ^ (-b)) * ENNReal.ofReal (t ^ (g - 1)) =
      ENNReal.ofReal (s ^ g / (g - b)) := by
  have h1 : ∀ t ∈ Ioi (0 : ℝ), (Iio s).indicator (fun _ ↦ ENNReal.ofReal (s ^ b)) t *
        ENNReal.ofReal (t ^ (-b)) * ENNReal.ofReal (t ^ (g - 1)) =
      (Iio s).indicator (fun t ↦ ENNReal.ofReal (s ^ b) * ENNReal.ofReal (t ^ (g - 1 - b))) t := by
    intro t (ht : 0 < t)
    by_cases hts : t ∈ Iio s
    · rw [indicator_of_mem hts, indicator_of_mem hts, mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
      congr 3; ring
    · simp [indicator_of_notMem hts]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, lintegral_const_mul _ (by fun_prop),
    setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_Ioc_rpow hs (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs _)]
  congr 1
  rw [show g - 1 - b + 1 = g - b by ring, mul_div_assoc', ← Real.rpow_add' hs (by linarith)]
  congr 2; ring

/-- On `(0, s]` the integrand of `lintegral_small` is `t^(g-1)`, so for `0 < g` and `s ≥ 0`,
`∫_{0 < t ≤ s} min(s, t)^a t^(-a) t^(g-1) dt = s^g / g`. -/
lemma lintegral_Ioc_min_rpow {s a g : ℝ} (hs : 0 ≤ s) (hg : 0 < g) :
    ∫⁻ t in Ioc 0 s, ENNReal.ofReal (min s t ^ a) * ENNReal.ofReal (t ^ (-a)) *
        ENNReal.ofReal (t ^ (g - 1)) =
      ENNReal.ofReal (s ^ g / g) := by
  have h1 : ∀ t ∈ Ioc 0 s, ENNReal.ofReal (min s t ^ a) * ENNReal.ofReal (t ^ (-a)) *
      ENNReal.ofReal (t ^ (g - 1)) = ENNReal.ofReal (t ^ (g - 1)) := by
    rintro t ⟨ht, hts⟩
    rw [min_eq_right hts, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioc h1, lintegral_Ioc_rpow hs (by linarith),
    show g - 1 + 1 = g by ring]

/-- On `(s, ∞)` the integrand of `lintegral_small` is `s^a t^(g-1-a)`, so for `g < a` and `s > 0`,
`∫_{t > s} min(s, t)^a t^(-a) t^(g-1) dt = s^g / (a - g)`. -/
lemma lintegral_Ioi_min_rpow {s a g : ℝ} (hs : 0 < s) (hga : g < a) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (min s t ^ a) * ENNReal.ofReal (t ^ (-a)) *
        ENNReal.ofReal (t ^ (g - 1)) =
      ENNReal.ofReal (s ^ g / (a - g)) := by
  have h2 : ∀ t ∈ Ioi s, ENNReal.ofReal (min s t ^ a) * ENNReal.ofReal (t ^ (-a)) *
      ENNReal.ofReal (t ^ (g - 1)) = ENNReal.ofReal (s ^ a) * ENNReal.ofReal (t ^ (g - 1 - a)) := by
    intro t (hts : s < t)
    have ht : 0 < t := hs.trans hts
    rw [min_eq_left hts.le, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← Real.rpow_add ht]
    congr 3; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul _ (by fun_prop),
    lintegral_Ioi_rpow hs (by linarith), ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
    show g - 1 - a + 1 = g - a by ring]
  have hp : s ^ a * s ^ (g - a) = s ^ g := by rw [← Real.rpow_add hs]; ring_nf
  rw [mul_div_assoc', mul_neg, hp, neg_div, ← div_neg, neg_sub]

/-- The integral coming from the small part `clamp x`: for `0 < g < a` and `s ≥ 0`,
`∫_{t > 0} min(s, t)^a t^(-a) t^(g-1) dt = s^g (1/g + 1/(a-g))`. -/
lemma lintegral_small {s a g : ℝ} (hs : 0 ≤ s) (hg : 0 < g) (hga : g < a) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (min s t ^ a) * ENNReal.ofReal (t ^ (-a)) *
        ENNReal.ofReal (t ^ (g - 1)) =
      ENNReal.ofReal (s ^ g * (1 / g + 1 / (a - g))) := by
  have ha : 0 < a := hg.trans hga
  rcases hs.eq_or_lt with rfl | hs
  · simp only [Real.zero_rpow hg.ne', zero_mul, ENNReal.ofReal_zero]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans (lintegral_zero)
    simp [min_eq_left ht.le, Real.zero_rpow ha.ne']
  rw [← Ioc_union_Ioi_eq_Ioi hs.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    lintegral_Ioc_min_rpow hs.le hg, lintegral_Ioi_min_rpow hs hga,
    ← ENNReal.ofReal_add (by positivity) (div_nonneg (by positivity) (by linarith))]
  congr 1
  ring

end MeasureTheory.NonlinearInterpolation.Calc
