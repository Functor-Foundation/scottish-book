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
import Funktor.P157.ApproxMax

/-!
# Scottish Book Problem 157: proof (Ward's question; Ornstein, O'Malley)

An approximately continuous function `f : ℝ → ℝ` whose upper right approximate derivative is
positive everywhere is nondecreasing.

Suppose `a < b` and `f b < f a`. If `f ≤ f a` on `(a, b)`, the hypothesis fails at `a`
(`ScottishBook157.not_upperRightApproxDerivPos`). Otherwise `f` exceeds `max (f a) (f b)` in
`(a, b)`, and O'Malley's theorem on approximate maxima (`ScottishBook157.exists_approxMax`) gives
a point `x` at which `{f > f x}` has density zero; the set of `h > 0` where the difference
quotient at `x` exceeds a positive constant lies in `{h | f (x + h) > f x}`, so it has right density
zero, against the hypothesis at `x`.

The proof follows the reformulation of O'Malley's argument by Beanland, Humke and Richards
[BHR16]; the steps are in `Funktor/P157/`. Deviations from [BHR16]: their assumption that level
sets are null is replaced by `ScottishBook157.not_maximum` (under the hypothesis `f` has no
maximum on an open interval; our own observation); Vitali's lemma gives the constants `ε/4` and
`4` instead of their `ε/2` and `2`; `ε_k = 1/(k+2)` instead of `1/k`; density along intervals
whose closure contains the point (`ScottishBook157.le_of_forall_dens_ge`) avoids their Remark 3;
the final case split goes directly through approximate maxima.

## References

* [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692.
* R. J. O'Malley, *Approximate maxima*, Fund. Math. 94 (1977), 75–81.
* D. Ornstein, *A characterization of monotone functions*, Illinois J. Math. 15 (1971), 73–76.
-/

open MeasureTheory Filter Topology Set

namespace Funktor.ScottishBook157

open _root_.ScottishBook157

/-- At a point `x` where `{f > f x}` has density zero along symmetric intervals, the upper right
approximate derivative is not positive. -/
lemma not_upperRightApproxDerivPos_of_dens {f : ℝ → ℝ} {x : ℝ}
    (hx : ∀ η > 0, ∃ δ > 0, ∀ ρ, 0 < ρ → ρ < δ → dens {t | f x < f t} (x - ρ) (x + ρ) ≤ η) :
    ¬ UpperRightApproxDerivPos f x := by
  rintro ⟨c, hc, hP⟩
  refine hP (tendsto_order.2 ⟨fun η hη ↦ ?_, fun η hη ↦ ?_⟩)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact hη.trans_le (div_nonneg ENNReal.toReal_nonneg hr.le)
  · obtain ⟨δ, hδ, hdδ⟩ := hx (η / 4) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have h1 := hdδ r hr.1 hr.2
    have hsub : {h | 0 < h ∧ c < (f (x + h) - f x) / h} ∩ Ioo 0 r ⊆
        {h | x + h ∈ {t | f x < f t}} ∩ Ioo (-r) r := by
      rintro h ⟨⟨hh, hq⟩, hh0, hhr⟩
      rw [lt_div_iff₀ hh] at hq
      refine ⟨?_, by linarith, hhr⟩
      simp only [mem_ofPred_eq]
      nlinarith
    have h2 := ENNReal.toReal_mono (volume_inter_Ioo_ne_top _ _ _) (measure_mono hsub)
    rw [volume_shift_inter_Ioo] at h2
    have h3 : x + r - (x - r) = 2 * r := by ring
    rw [dens, h3, div_le_iff₀ (by linarith [hr.1])] at h1
    rw [div_lt_iff₀ hr.1]
    have := mul_pos hη hr.1
    linarith

theorem scottish_book_157 : type_of% _root_.ScottishBook157.scottish_book_157 := by
  intro f hc hd a b hab
  by_contra hlt
  rw [not_le] at hlt
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ hlt)
  by_cases hex : ∃ t ∈ Ioo a b, f a < f t
  · obtain ⟨t, ht, hat⟩ := hex
    have hadm : Adm f (f a) a b := ⟨t, ht, max_lt (max_lt hat (hlt.trans hat)) hat⟩
    obtain ⟨x, -, -, hx⟩ := exists_approxMax hc hd hadm
    exact not_upperRightApproxDerivPos_of_dens hx (hd x)
  · push Not at hex
    exact not_upperRightApproxDerivPos (sub_pos.2 hab')
      (fun s hs ↦ hex _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hd a)

example : type_of% scottish_book_157 = type_of% _root_.ScottishBook157.scottish_book_157 := rfl

/-- The hypotheses are satisfiable: the identity satisfies both. -/
theorem hypotheses_id :
    (∀ x, ApproxContinuousAt id x) ∧ ∀ x, UpperRightApproxDerivPos id x := by
  refine ⟨fun x ε hε ↦ ?_, fun x ↦ ⟨1 / 2, by norm_num, fun h ↦ ?_⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have : {h : ℝ | ε ≤ |id (x + h) - id x|} ∩ Ioo (-r) r = ∅ := by
      refine eq_empty_of_forall_notMem fun h ⟨hh, hr'⟩ ↦ ?_
      simp only [mem_ofPred_eq, id, add_sub_cancel_left] at hh
      have := abs_lt.2 ⟨hr'.1, hr'.2⟩
      linarith [hr.2]
    rw [this, measure_empty, ENNReal.toReal_zero, zero_div]
  · have h1 : Tendsto (fun r : ℝ ↦ (volume ({h | 0 < h ∧ 1 / 2 < (id (x + h) - id x) / h} ∩
        Ioo 0 r)).toReal / r) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have : {h : ℝ | 0 < h ∧ 1 / 2 < (id (x + h) - id x) / h} ∩ Ioo 0 r = Ioo 0 r := by
        refine inter_eq_right.2 fun h hh ↦ ⟨hh.1, ?_⟩
        simp only [id, add_sub_cancel_left, div_self hh.1.ne']
        norm_num
      rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), sub_zero,
        div_self hr.ne']
    exact one_ne_zero (tendsto_nhds_unique h1 h)

end Funktor.ScottishBook157
