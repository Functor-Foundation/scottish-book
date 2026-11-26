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
import FormalConjectures.ScottishBook.«157»
import FormalConjecturesForMathlib.MeasureTheory.Covering.ApproximateContinuity
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Scottish Book Problem 157: translation of the definitions

First file of the proof of `ScottishBook157.scottish_book_157` (Ward; answered positively by
Ornstein and O'Malley), completed in `Funktor/ScottishBook157.lean` along the proof of
Beanland, Humke and Richards (arXiv:1510.06692).

* `ScottishBook157.ApproxContinuousAt.approximatelyContinuousAt`: the approximate continuity of
  the statement (symmetric open intervals, real-valued ratios) implies the library notion
  `MeasureTheory.ApproximatelyContinuousAt` (closed balls); hence
  `ScottishBook157.aemeasurable_of_approxContinuous`: such a function is a.e. measurable.
* `ScottishBook157.volume_lt_inter_Ioo_pos`: at a point `t` with `y < f t`, the set `{f > y}` has
  positive measure in every left neighbourhood of `t`.
* `ScottishBook157.not_upperRightApproxDerivPos`: if `f ≤ f x` just to the right of `x`, the
  hypothesis on the upper right approximate derivative fails at `x`.
* `ScottishBook157.exists_level_point`: under both hypotheses of the statement, if `a ≤ b` and
  `f b < y < f a`, the point `s = sup {t ∈ [a, b] | y < f t}` satisfies `f s < y`, `f ≤ y` on
  `(s, b]`, `{f > y}` has positive measure in every left neighbourhood of `s` and density zero
  at `s`.

The main proof uses only the first three items; `exists_level_point` was written before the
covering argument of O'Malley (*Approximate maxima*, Fund. Math. 94 (1977), 75–81, in the form of
Beanland, Humke and Richards) was available, and is kept as a standalone lemma.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScottishBook157

lemma volume_shift_inter_Ioo (E : Set ℝ) (x r : ℝ) :
    volume ({h | x + h ∈ E} ∩ Ioo (-r) r) = volume (E ∩ Ioo (x - r) (x + r)) := by
  have : {h | x + h ∈ E} ∩ Ioo (-r) r = (fun h ↦ x + h) ⁻¹' (E ∩ Ioo (x - r) (x + r)) := by
    ext h
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [this, measure_preimage_add]

lemma volume_inter_Ioo_le (E : Set ℝ) (r : ℝ) :
    volume (E ∩ Ioo (-r) r) ≤ ENNReal.ofReal (2 * r) :=
  (measure_mono inter_subset_right).trans (by rw [Real.volume_Ioo]; ring_nf; exact le_rfl)

lemma DensityZeroAtZero.tendsto_ennreal {E : Set ℝ} (hE : DensityZeroAtZero E) :
    Tendsto (fun r ↦ volume (E ∩ Ioo (-r) r) / ENNReal.ofReal (2 * r)) (𝓝[>] 0) (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hE
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hfin : volume (E ∩ Ioo (-r) r) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (volume_inter_Ioo_le E r)
  simp only [Function.comp_apply]
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_toReal hfin]

lemma DensityZeroAtZero.mono {E F : Set ℝ} (hE : DensityZeroAtZero E) (hFE : F ⊆ E) :
    DensityZeroAtZero F := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    gcongr
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_inter_Ioo_le E r)

/-- The approximate continuity of the statement implies approximate continuity in the sense of
the library (closed balls, extended nonnegative reals). -/
theorem ApproxContinuousAt.approximatelyContinuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ApproxContinuousAt f x) : ApproximatelyContinuousAt volume f x := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hE := (hf ε hε).tendsto_ennreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE ?_ ?_
  · exact Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.volume_closedBall]
    refine ENNReal.div_le_div_right ?_ _
    calc volume ({y | f y ∉ U} ∩ Metric.closedBall x r)
        ≤ volume ({y | ε ≤ |f y - f x|} ∩ Ioo (x - r) (x + r) ∪ {x - r, x + r}) := by
          refine measure_mono fun y ⟨hy, hyr⟩ ↦ ?_
          rw [Real.closedBall_eq_Icc] at hyr
          have h1 : ε ≤ |f y - f x| := by
            by_contra h
            exact hy (hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith))
          rcases eq_or_lt_of_le hyr.1 with h | h
          · exact Or.inr (by simp [h])
          rcases eq_or_lt_of_le hyr.2 with h' | h'
          · exact Or.inr (by simp [h'])
          exact Or.inl ⟨h1, h, h'⟩
      _ ≤ volume ({y | ε ≤ |f y - f x|} ∩ Ioo (x - r) (x + r)) + volume ({x - r, x + r} : Set ℝ) :=
          measure_union_le _ _
      _ = volume ({h | ε ≤ |f (x + h) - f x|} ∩ Ioo (-r) r) := by
          rw [(Set.toFinite ({x - r, x + r} : Set ℝ)).measure_zero, add_zero]
          exact (volume_shift_inter_Ioo {y | ε ≤ |f y - f x|} x r).symm

/-- A function satisfying the hypothesis `hc` of the statement is almost everywhere measurable. -/
theorem aemeasurable_of_approxContinuous {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x) :
    AEMeasurable f :=
  aemeasurable_of_forall_approximatelyContinuousAt fun x ↦ (hc x).approximatelyContinuousAt

/-- If `E` has density zero at `0`, its complement meets every left neighbourhood `(-ρ, 0)` of
`0` in a set of positive measure. -/
lemma DensityZeroAtZero.volume_compl_Ioo_neg_pos {E : Set ℝ} (hE : DensityZeroAtZero E) {ρ : ℝ}
    (hρ : 0 < ρ) : 0 < volume (Eᶜ ∩ Ioo (-ρ) 0) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (volume (E ∩ Ioo (-r) r)).toReal / (2 * r) < 1 / 2 :=
    hE (Iio_mem_nhds (by norm_num))
  obtain ⟨r, hr, hrρ⟩ := (hev.and (Ioo_mem_nhdsGT hρ)).exists
  have hr0 : 0 < r := hrρ.1
  have hlt : volume (E ∩ Ioo (-r) r) < ENNReal.ofReal r := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_inter_Ioo_le E r))]
    rw [div_lt_iff₀ (by linarith)] at hr
    linarith
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have h1 : volume (Eᶜ ∩ Ioo (-r) 0) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (Ioo_subset_Ioo_left (by linarith))) h0
  have : volume (Ioo (-r) 0) ≤ volume (E ∩ Ioo (-r) r) := by
    calc volume (Ioo (-r) 0) ≤ volume (E ∩ Ioo (-r) r ∪ Eᶜ ∩ Ioo (-r) 0) := by
          refine measure_mono fun t ht ↦ ?_
          by_cases htE : t ∈ E
          · exact Or.inl ⟨htE, ht.1, by linarith [ht.2]⟩
          · exact Or.inr ⟨htE, ht⟩
      _ ≤ volume (E ∩ Ioo (-r) r) + volume (Eᶜ ∩ Ioo (-r) 0) := measure_union_le _ _
      _ = volume (E ∩ Ioo (-r) r) := by rw [h1, add_zero]
  rw [Real.volume_Ioo, sub_neg_eq_add, zero_add] at this
  exact (lt_irrefl _ (this.trans_lt hlt))

/-- At a point `t` of approximate continuity with `y < f t`, the set `{f > y}` meets every left
neighbourhood of `t` in a set of positive measure. -/
lemma volume_lt_inter_Ioo_pos {f : ℝ → ℝ} {t y ρ : ℝ} (hf : ApproxContinuousAt f t)
    (hy : y < f t) (hρ : 0 < ρ) : 0 < volume ({s | y < f s} ∩ Ioo (t - ρ) t) := by
  have h := (hf (f t - y) (by linarith)).volume_compl_Ioo_neg_pos hρ
  rw [← measure_preimage_add volume t ({s | y < f s} ∩ Ioo (t - ρ) t)]
  refine h.trans_le (measure_mono ?_)
  rintro h ⟨hh, h1, h2⟩
  have hh' : |f (t + h) - f t| < f t - y := not_le.1 hh
  refine ⟨?_, by linarith, by linarith⟩
  show y < f (t + h)
  linarith [neg_abs_le (f (t + h) - f t)]

/-- If `f` does not exceed `f x` immediately to the right of `x`, then the hypothesis on the
upper right approximate derivative fails at `x`. -/
lemma not_upperRightApproxDerivPos {f : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo 0 δ, f (x + t) ≤ f x) : ¬ UpperRightApproxDerivPos f x := by
  rintro ⟨c, hc, hP⟩
  refine hP (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have : {h | 0 < h ∧ c < (f (x + h) - f x) / h} ∩ Ioo 0 r = ∅ := by
    refine eq_empty_of_forall_notMem fun t ⟨⟨ht0, htc⟩, _, htr⟩ ↦ ?_
    have := h t ⟨ht0, htr.trans hr.2⟩
    have : (f (x + t) - f x) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le
    linarith
  simp [this]

/-- The level-set lemma (nodes 5–6 of the blueprint). If `f a > y > f b` with `a ≤ b`, there is a
point `s` of `[a, b]` beyond which `f ≤ y` (in the proof, the last such point) satisfying
`f s < y`, such that the set `{f > y}` has positive measure in every left neighbourhood of `s`,
and density zero at `s`. -/
theorem exists_level_point {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hd : ∀ x, UpperRightApproxDerivPos f x) {a b y : ℝ} (hab : a ≤ b) (hb : f b < y)
    (ha : y < f a) :
    ∃ s ∈ Icc a b, f s < y ∧ (∀ t ∈ Ioc s b, f t ≤ y) ∧
      (∀ r > 0, 0 < volume ({t | y < f t} ∩ Ioo (s - r) s)) ∧
      DensityZeroAtZero {h | y < f (s + h)} := by
  set T := {t | t ∈ Icc a b ∧ y < f t}
  have haT : a ∈ T := ⟨⟨le_rfl, hab⟩, ha⟩
  have hbdd : BddAbove T := ⟨b, fun t ht ↦ ht.1.2⟩
  set s := sSup T
  have has : a ≤ s := le_csSup hbdd haT
  have hsb : s ≤ b := csSup_le ⟨a, haT⟩ fun t ht ↦ ht.1.2
  have hright : ∀ t ∈ Ioc s b, f t ≤ y := by
    intro t ht
    by_contra h
    exact absurd (le_csSup hbdd ⟨⟨has.trans ht.1.le, ht.2⟩, not_le.1 h⟩) (not_le.2 ht.1)
  have hfs : f s < y := by
    by_contra h
    rw [not_lt] at h
    rcases eq_or_lt_of_le hsb with hsb' | hsb'
    · rw [hsb'] at h; linarith
    refine not_upperRightApproxDerivPos (sub_pos.2 hsb') (fun t ht ↦ ?_) (hd s)
    exact (hright _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans h
  refine ⟨s, ⟨has, hsb⟩, hfs, hright, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨t, htT, hst⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (show s - r < s by linarith)
    have hts : t ≤ s := le_csSup hbdd htT
    have hts' : t < s := lt_of_le_of_ne hts fun h ↦ by rw [h] at htT; linarith [htT.2]
    refine (volume_lt_inter_Ioo_pos (hc t) htT.2 (sub_pos.2 hst)).trans_le (measure_mono ?_)
    exact inter_subset_inter_right _ (Ioo_subset_Ioo (by linarith) hts'.le)
  · refine (hc s (y - f s) (by linarith)).mono fun h hh ↦ ?_
    simp only [mem_ofPred_eq] at hh ⊢
    rw [abs_of_pos (by linarith)]
    linarith

end ScottishBook157
