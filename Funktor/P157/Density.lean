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
import Funktor.P157.Levels

/-!
# Scottish Book Problem 157: densities on intervals and levels below the top

Nodes B1–B3 of the blueprint for `ScottishBook157.scottish_book_157`, following the proof of
O'Malley's theorem on approximate maxima as reformulated by Beanland, Humke and Richards
[BHR16, Remarks 2–4 and 6].

* `ScottishBook157.dens E u v`: the relative measure of `E` in `(u, v)`.
* `ScottishBook157.DensityZeroAtZero.exists_dens_lt`: density zero at `x` makes the relative
  measure small in every short interval whose closure contains `x`.
* `ScottishBook157.le_of_forall_dens_ge`, `ScottishBook157.exists_dens_gt`: for `f`
  approximately continuous at `x`, if `{f > y}` keeps relative measure `≥ η` in arbitrarily short
  intervals around `x` then `y ≤ f x`; if `y < f x` then `{f > y}` has density one at `x`.
* `ScottishBook157.not_maximum`: under the derivative hypothesis, `f` has no maximum on an open
  interval (this replaces the assumption that level sets are null in [BHR16]).
* `ScottishBook157.exists_level_volume_lt`: for every `η > 0` there is a level `r` above a given
  `α`, still exceeded on `(c, d)`, with `λ({f > r} ∩ (c, d)) < η`.

## References

* [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692.
* R. J. O'Malley, *Approximate maxima*, Fund. Math. 94 (1977), 75–81.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScottishBook157

/-- Relative measure of `E` in the open interval `(u, v)`. -/
noncomputable def dens (E : Set ℝ) (u v : ℝ) : ℝ := (volume (E ∩ Ioo u v)).toReal / (v - u)

lemma volume_inter_Ioo_ne_top (E : Set ℝ) (u v : ℝ) : volume (E ∩ Ioo u v) ≠ ∞ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono inter_subset_right)

lemma dens_nonneg (E : Set ℝ) {u v : ℝ} (huv : u < v) : 0 ≤ dens E u v :=
  div_nonneg ENNReal.toReal_nonneg (by linarith)

lemma dens_mono {E F : Set ℝ} (h : E ⊆ F) (u : ℝ) {v : ℝ} (huv : u < v) :
    dens E u v ≤ dens F u v := by
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (volume_inter_Ioo_ne_top F u v)
    (measure_mono (inter_subset_inter_left _ h))) (by linarith)

/-- An interval `(u, v)` whose closure contains `x` sits in the symmetric interval of radius
`v - u` around `x`, so its relative measure is at most twice the symmetric ratio. -/
lemma dens_le_two_mul {E : Set ℝ} {x u v : ℝ} (hux : u ≤ x) (hxv : x ≤ v) (huv : u < v) :
    dens E u v ≤ 2 * ((volume ({h | x + h ∈ E} ∩ Ioo (-(v - u)) (v - u))).toReal /
      (2 * (v - u))) := by
  rw [volume_shift_inter_Ioo, dens, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (volume_inter_Ioo_ne_top _ _ _)
    (measure_mono (inter_subset_inter_right _ (Ioo_subset_Ioo (by linarith) (by linarith)))))
    (by linarith)

/-- Density zero at `x` (in the sense of the statement) controls the relative measure in every
short interval whose closure contains `x`. -/
lemma DensityZeroAtZero.exists_dens_lt {E : Set ℝ} {x : ℝ}
    (hE : DensityZeroAtZero {h | x + h ∈ E}) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, u ≤ x → x ≤ v → u < v → v - u < δ → dens E u v < η := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hE (Iio_mem_nhds (half_pos hη)))
  refine ⟨δ, hδ, fun u v hux hxv huv hδ' ↦ (dens_le_two_mul hux hxv huv).trans_lt ?_⟩
  have := hsub ⟨sub_pos.2 huv, hδ'⟩
  simp only [mem_preimage, mem_Iio] at this
  linarith

/-- If `f` is approximately continuous at `x` and `{f > y}` has relative measure at least `η` in
arbitrarily short intervals whose closure contains `x`, then `y ≤ f x`. -/
lemma le_of_forall_dens_ge {f : ℝ → ℝ} {x y η : ℝ} (hc : ApproxContinuousAt f x) (hη : 0 < η)
    (h : ∀ δ > 0, ∃ u v, u ≤ x ∧ x ≤ v ∧ u < v ∧ v - u < δ ∧ η ≤ dens {t | y < f t} u v) :
    y ≤ f x := by
  by_contra hxy
  rw [not_le] at hxy
  have hE : DensityZeroAtZero {h | x + h ∈ {t | y < f t}} :=
    (hc (y - f x) (by linarith)).mono fun h hh ↦ by
      simp only [mem_ofPred_eq] at hh ⊢
      rw [abs_of_pos (by linarith)]
      linarith
  obtain ⟨δ, hδ, hd⟩ := hE.exists_dens_lt hη
  obtain ⟨u, v, hux, hxv, huv, hlen, hge⟩ := h δ hδ
  exact absurd (hd u v hux hxv huv hlen) (not_lt.2 hge)

/-- If `f` is approximately continuous at `x` and `y < f x`, then `{f > y}` has density one at
`x` along intervals whose closure contains `x`. -/
lemma exists_dens_gt {f : ℝ → ℝ} {x y : ℝ} (hc : ApproxContinuousAt f x) (hxy : y < f x)
    {η : ℝ} (hη : η < 1) :
    ∃ δ > 0, ∀ u v, u ≤ x → x ≤ v → u < v → v - u < δ → η < dens {t | y < f t} u v := by
  have hE : DensityZeroAtZero {h | x + h ∈ {t | y < f t}ᶜ} :=
    (hc (f x - y) (by linarith)).mono fun h hh ↦ by
      simp only [mem_ofPred_eq, mem_compl_iff, not_lt] at hh ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨δ, hδ, hd⟩ := hE.exists_dens_lt (sub_pos.2 hη)
  refine ⟨δ, hδ, fun u v hux hxv huv hlen ↦ ?_⟩
  have h1 := hd u v hux hxv huv hlen
  have hsum : v - u ≤ (volume ({t | y < f t} ∩ Ioo u v)).toReal +
      (volume ({t | y < f t}ᶜ ∩ Ioo u v)).toReal := by
    rw [← ENNReal.toReal_add (volume_inter_Ioo_ne_top _ _ _) (volume_inter_Ioo_ne_top _ _ _)]
    have : volume (Ioo u v) ≤ volume ({t | y < f t} ∩ Ioo u v) +
        volume ({t | y < f t}ᶜ ∩ Ioo u v) := by
      refine (measure_mono fun t ht ↦ ?_).trans (measure_union_le _ _)
      by_cases hty : y < f t
      · exact Or.inl ⟨hty, ht⟩
      · exact Or.inr ⟨hty, ht⟩
    rw [Real.volume_Ioo] at this
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨volume_inter_Ioo_ne_top _ _ _,
      volume_inter_Ioo_ne_top _ _ _⟩) this
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  unfold dens at h1 ⊢
  rw [div_lt_iff₀ (by linarith)] at h1
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- Under the hypothesis `hd`, `f` has no maximum on an open interval. -/
lemma not_maximum {f : ℝ → ℝ} (hd : ∀ x, UpperRightApproxDerivPos f x) {c d t : ℝ}
    (ht : t ∈ Ioo c d) : ∃ s ∈ Ioo c d, f t < f s := by
  by_contra h
  push Not at h
  exact not_upperRightApproxDerivPos (sub_pos.2 ht.2)
    (fun s hs ↦ h _ ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩) (hd t)

/-- An approximately continuous function is null measurable. -/
lemma nullMeasurable_of_approxContinuous {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x) :
    NullMeasurable f volume :=
  nullMeasurable_of_forall_approximatelyContinuousAt fun x ↦ (hc x).approximatelyContinuousAt

/-- A sequence of levels exhausting the values of `f` on `(c, d)` from below, all above `α` and
all exceeded somewhere on `(c, d)`. Uses that `f` has no maximum on `(c, d)`. -/
lemma exists_levels {f : ℝ → ℝ} (hd : ∀ x, UpperRightApproxDerivPos f x) {c d α : ℝ}
    (hα : ∃ t ∈ Ioo c d, α < f t) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ n, α < r n) ∧ (∀ n, ∃ t ∈ Ioo c d, r n < f t) ∧
      ∀ t ∈ Ioo c d, ∃ n, f t ≤ r n := by
  obtain ⟨t₀, ht₀, hαt₀⟩ := hα
  by_cases hb : BddAbove (f '' Ioo c d)
  · set s := sSup (f '' Ioo c d)
    have hle : ∀ t ∈ Ioo c d, f t ≤ s := fun t ht ↦ le_csSup hb (mem_image_of_mem f ht)
    have hαs : α < s := hαt₀.trans_le (hle t₀ ht₀)
    refine ⟨fun n ↦ s - (s - α) / (n + 2), fun m n hmn ↦ ?_, fun n ↦ ?_, fun n ↦ ?_,
      fun t ht ↦ ?_⟩
    · have : (m : ℝ) + 2 ≤ n + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have := div_le_div_of_nonneg_left (sub_pos.2 hαs).le (by positivity) this
      simp only
      linarith
    · have : (s - α) / (n + 2) < s - α :=
        div_lt_self (sub_pos.2 hαs) (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
      simp only
      linarith
    · obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨f t₀, mem_image_of_mem f ht₀⟩
        (show s - (s - α) / (n + 2) < s from sub_lt_self _ (div_pos (sub_pos.2 hαs)
          (by positivity)))
      exact ⟨t, ht, hlt⟩
    · obtain ⟨t', ht', hlt⟩ := not_maximum hd ht
      have hpos : 0 < s - f t := sub_pos.2 (hlt.trans_le (hle t' ht'))
      obtain ⟨n, hn⟩ := exists_nat_gt ((s - α) / (s - f t))
      refine ⟨n, ?_⟩
      have h2 : (s - α) / (n + 2) ≤ s - f t := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hn
        nlinarith
      simp only
      linarith
  · rw [not_bddAbove_iff] at hb
    refine ⟨fun n ↦ α + n + 1, fun m n hmn ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun t _ ↦ ?_⟩
    · have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      simp only
      linarith
    · have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only
      linarith
    · obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := hb (α + n + 1)
      exact ⟨t, ht, hlt⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge (f t - α)
      exact ⟨n, by simp only; linarith⟩

/-- Remark 6 of Beanland–Humke–Richards in our setting: levels just below the top of `f` on
`(c, d)` cut out sets `{f > r} ∩ (c, d)` of arbitrarily small measure. -/
lemma exists_level_volume_lt {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hd : ∀ x, UpperRightApproxDerivPos f x) {c d α : ℝ} (hα : ∃ t ∈ Ioo c d, α < f t)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r, α < r ∧ (∃ t ∈ Ioo c d, r < f t) ∧ volume ({t | r < f t} ∩ Ioo c d) < η := by
  obtain ⟨r, hmono, hαr, hex, hall⟩ := exists_levels hd hα
  have hf := nullMeasurable_of_approxContinuous hc
  have hT := tendsto_measure_iInter_atTop (μ := volume)
    (s := fun n ↦ {t | r n < f t} ∩ Ioo c d)
    (fun n ↦ (hf measurableSet_Ioi).inter measurableSet_Ioo.nullMeasurableSet)
    (fun m n hmn ↦ inter_subset_inter_left _ fun t (ht : r n < f t) ↦ (hmono hmn).trans_lt ht)
    ⟨0, volume_inter_Ioo_ne_top _ _ _⟩
  have hempty : (⋂ n, {t | r n < f t} ∩ Ioo c d) = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht ↦ ?_
    rw [mem_iInter] at ht
    obtain ⟨n, hn⟩ := hall t (ht 0).2
    exact absurd (ht n).1 (not_lt.2 hn)
  rw [hempty, measure_empty] at hT
  obtain ⟨n, hn⟩ := (hT.eventually (Iio_mem_nhds hη)).exists
  exact ⟨r n, hαr n, hex n, hn⟩

end ScottishBook157
