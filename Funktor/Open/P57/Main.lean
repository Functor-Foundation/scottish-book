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
import Funktor.Open.P57.Series

/-!
# Scottish Book Problem 57: the answer is positive

For `ω`, `φ` as in the problem let `sym ω t = min (ω t) (ω (-t))` and `gq ω t = sym ω t / t`.
We choose scales `lam j → 0` at which `gq ω` is almost a record minimum (`step`,
`exists_scales`) and take the sawtooth series with amplitudes `sym ω (lam j) / 4`.
The upper bound `|f (x + h) - f x| < ω h` comes from `Scales.abs_F_sub_le` with the least `J`
such that `lam J ≤ |h|`; the large increments come from `Scales.exists_big_increment` on the side
on which `ω` is smaller.
-/

namespace Funktor.Open.P57

open ScottishBook57 Filter Topology

theorem ev_punctured {p : ℝ → Prop} (h : ∀ᶠ h in 𝓝[≠] (0 : ℝ), p h) :
    ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ → p h := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, hp⟩ := h
  exact ⟨δ, hδ, fun y hy hyδ ↦ hp (by rwa [Real.dist_eq, sub_zero]) hy⟩

/-- The symmetrization of `ω`. -/
noncomputable def sym (ω : ℝ → ℝ) (t : ℝ) : ℝ := min (ω t) (ω (-t))

/-- The quotient `sym ω t / t`. -/
noncomputable def gq (ω : ℝ → ℝ) (t : ℝ) : ℝ := sym ω t / t

variable {ω φ : ℝ → ℝ}

theorem sym_pos (hω : IsGauge ω) {t : ℝ} (ht : 0 < t) : 0 < sym ω t :=
  lt_min (hω.pos t ht.ne') (hω.pos (-t) (neg_ne_zero.mpr ht.ne'))

theorem sym_mono (hω : IsGauge ω) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : sym ω s ≤ sym ω t :=
  min_le_min (hω.mono_right s t hs hst) (hω.mono_left s t hs hst)

theorem sym_le (ω : ℝ → ℝ) (h : ℝ) : sym ω |h| ≤ ω h := by
  rcases abs_cases h with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]
    exact min_le_left _ _
  · rw [e, sym, neg_neg]
    exact min_le_right _ _

theorem step (hω : IsGauge ω) (h1 : Tendsto (fun h ↦ ω h / |h|) (𝓝[≠] 0) atTop)
    (h2 : Tendsto (fun h ↦ ω h / φ h) (𝓝[≠] 0) atTop) (n : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∃ μ, 0 < μ ∧ μ ≤ lam / 2 ∧ (∀ s, 0 < s → s ≤ μ → gq ω μ ≤ 2 * gq ω s) ∧
      16 * gq ω lam ≤ gq ω μ ∧ sym ω μ ≤ sym ω lam / 16 ∧
      ∀ h, h ≠ 0 → |h| ≤ μ → (n : ℝ) ≤ ω h / φ h := by
  have hsl := sym_pos hω hlam
  have hg : 0 < gq ω lam := div_pos hsl hlam
  obtain ⟨δ1, hδ1, H1⟩ := ev_punctured (tendsto_atTop.mp h2 n)
  obtain ⟨δ2, hδ2, H2⟩ := ev_punctured
    ((tendsto_order.mp hω.tendsto).2 (sym ω lam / 16) (by positivity))
  obtain ⟨δ3, hδ3, H3⟩ := ev_punctured (tendsto_atTop.mp h1 (32 * gq ω lam))
  have hm : 0 < min (min δ1 δ2) (min δ3 lam) := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hlam)
  have m1 : min (min δ1 δ2) (min δ3 lam) ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ1 δ2) (min δ3 lam) ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ1 δ2) (min δ3 lam) ≤ δ3 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min (min δ1 δ2) (min δ3 lam) ≤ lam := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ, 0 < δ ∧ δ = min (min δ1 δ2) (min δ3 lam) / 2 :=
    ⟨_, by positivity, rfl⟩
  have hbig : ∀ s, 0 < s → s ≤ δ → 32 * gq ω lam ≤ gq ω s := by
    intro s hs hsδ
    have ha := H3 s hs.ne' (by rw [abs_of_pos hs]; linarith)
    have hb := H3 (-s) (neg_ne_zero.mpr hs.ne') (by rw [abs_neg, abs_of_pos hs]; linarith)
    rw [abs_of_pos hs] at ha
    rw [abs_neg, abs_of_pos hs] at hb
    unfold gq sym
    rw [le_div_iff₀ hs] at ha hb ⊢
    exact le_min ha hb
  have hne : (gq ω '' Set.Ioc 0 δ).Nonempty := ⟨_, δ, ⟨hδ, le_rfl⟩, rfl⟩
  have hbdd : BddBelow (gq ω '' Set.Ioc 0 δ) :=
    ⟨32 * gq ω lam, by rintro _ ⟨s, hs, rfl⟩; exact hbig s hs.1 hs.2⟩
  have hI32 : 32 * gq ω lam ≤ sInf (gq ω '' Set.Ioc 0 δ) :=
    le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact hbig s hs.1 hs.2)
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hμI⟩ := exists_lt_of_csInf_lt hne
    (show sInf (gq ω '' Set.Ioc 0 δ) < 2 * sInf (gq ω '' Set.Ioc 0 δ) by linarith)
  refine ⟨μ, hμ.1, by linarith [hμ.2], fun s hs hsμ ↦ ?_, ?_, ?_, fun h hh hhμ ↦ ?_⟩
  · have : sInf (gq ω '' Set.Ioc 0 δ) ≤ gq ω s := csInf_le hbdd ⟨s, ⟨hs, hsμ.trans hμ.2⟩, rfl⟩
    linarith
  · have : sInf (gq ω '' Set.Ioc 0 δ) ≤ gq ω μ := csInf_le hbdd ⟨μ, hμ, rfl⟩
    linarith
  · exact (min_le_left _ _).trans
      (H2 μ hμ.1.ne' (by rw [abs_of_pos hμ.1]; linarith [hμ.2])).le
  · exact H1 h hh (by linarith [hμ.2])

theorem exists_scales (hω : IsGauge ω) (h1 : Tendsto (fun h ↦ ω h / |h|) (𝓝[≠] 0) atTop)
    (h2 : Tendsto (fun h ↦ ω h / φ h) (𝓝[≠] 0) atTop) :
    ∃ lam : ℕ → ℝ, (∀ j, 0 < lam j) ∧ (∀ j, lam (j + 1) ≤ lam j / 2) ∧
      (∀ j s, 0 < s → s ≤ lam j → gq ω (lam j) ≤ 2 * gq ω s) ∧
      (∀ j, 16 * gq ω (lam j) ≤ gq ω (lam (j + 1))) ∧
      (∀ j, sym ω (lam (j + 1)) ≤ sym ω (lam j) / 16) ∧
      ∀ j h, h ≠ 0 → |h| ≤ lam j → (j : ℝ) ≤ ω h / φ h := by
  choose! nxt hnxt using step hω h1 h2
  obtain ⟨lam, hlam0, hlamS⟩ : ∃ lam : ℕ → ℝ, lam 0 = nxt 0 1 ∧
      ∀ j, lam (j + 1) = nxt (j + 1) (lam j) :=
    ⟨fun j ↦ Nat.rec (nxt 0 1) (fun n prev ↦ nxt (n + 1) prev) j, rfl, fun _ ↦ rfl⟩
  have hpos : ∀ j, 0 < lam j := by
    intro j
    induction j with
    | zero => rw [hlam0]; exact (hnxt 0 1 one_pos).1
    | succ j ih => rw [hlamS]; exact (hnxt (j + 1) (lam j) ih).1
  refine ⟨lam, hpos, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hlamS]; exact (hnxt (j + 1) (lam j) (hpos j)).2.1
  · cases j with
    | zero => rw [hlam0]; exact (hnxt 0 1 one_pos).2.2.1
    | succ j => rw [hlamS]; exact (hnxt (j + 1) (lam j) (hpos j)).2.2.1
  · rw [hlamS]; exact (hnxt (j + 1) (lam j) (hpos j)).2.2.2.1
  · rw [hlamS]; exact (hnxt (j + 1) (lam j) (hpos j)).2.2.2.2.1
  · cases j with
    | zero => rw [hlam0]; exact (hnxt 0 1 one_pos).2.2.2.2.2
    | succ j => rw [hlamS]; exact (hnxt (j + 1) (lam j) (hpos j)).2.2.2.2.2

theorem main : type_of% scottish_book_57 := by
  intro ω φ hω hφ h1 h2
  obtain ⟨lam, hpos, hhalf, hrec, hg16, hω16, hratio⟩ := exists_scales hω h1 h2
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j = 1 / 4 * sym ω (lam j) := ⟨_, fun _ ↦ rfl⟩
  have S : Scales a lam :=
    { a_pos := fun j ↦ by
        have := sym_pos hω (hpos j)
        rw [ha]
        positivity
      lam_pos := hpos
      a_step := fun j ↦ by
        have := hω16 j
        rw [ha, ha]
        linarith
      r_step := fun j ↦ by
        have := hg16 j
        unfold gq at this
        rw [ha, ha, mul_div_assoc, mul_div_assoc]
        linarith }
  have hanti : ∀ j k, j ≤ k → lam k ≤ lam j := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (by linarith [hhalf m, hpos m]) ih
  have hsmall : ∀ t, 0 < t → ∃ j, lam j ≤ t := by
    intro t ht
    have hle : ∀ j, lam j ≤ lam 0 * (1 / 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hhalf j
        rw [pow_succ]
        linarith
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos ht (hpos 0))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨j, (hle j).trans ?_⟩
    have := (lt_div_iff₀ (hpos 0)).mp hj
    linarith
  refine ⟨F a lam, fun x h hh ↦ ?_, fun x C ↦ ?_⟩
  · -- the upper bound
    have ht : 0 < |h| := abs_pos.mpr hh
    have hsym := sym_pos hω ht
    classical
    obtain ⟨J, hJ, hJmin⟩ : ∃ J, lam J ≤ |h| ∧ ∀ m < J, ¬ lam m ≤ |h| :=
      ⟨Nat.find (hsmall |h| ht), Nat.find_spec (hsmall |h| ht),
        fun m hm ↦ Nat.find_min (hsmall |h| ht) hm⟩
    have hb := S.abs_F_sub_le x h J
    have htail : a J ≤ 1 / 4 * sym ω |h| := by
      have := sym_mono hω (hpos J) hJ
      rw [ha]
      linarith
    have hhead : |h| * crs a lam J ≤ 8 / 15 * sym ω |h| := by
      by_cases hJ0 : J = 0
      · rw [hJ0]
        simp only [crs, Finset.range_zero, Finset.sum_empty, mul_zero]
        positivity
      · obtain ⟨J', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
        have c1 := S.crs_succ_le J'
        have e1 : a J' / lam J' = 1 / 4 * gq ω (lam J') := by
          rw [ha, gq]
          ring
        have e2 : |h| * gq ω |h| = sym ω |h| := by
          unfold gq
          field_simp
        have hr := hrec J' |h| ht (not_le.mp (hJmin J' (Nat.lt_succ_self J'))).le
        calc |h| * crs a lam (J' + 1) ≤ |h| * (16 / 15 * (1 / 4 * (2 * gq ω |h|))) := by
              apply mul_le_mul_of_nonneg_left _ ht.le
              rw [e1] at c1
              linarith
          _ = 8 / 15 * (|h| * gq ω |h|) := by ring
          _ = 8 / 15 * sym ω |h| := by rw [e2]
    have := sym_le ω h
    linarith
  · -- large increments
    by_contra hcon
    rw [Filter.not_frequently] at hcon
    obtain ⟨δ, hδ, H⟩ := ev_punctured hcon
    obtain ⟨j0, hj0⟩ := hsmall δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (80 * C)
    obtain ⟨j, hjδ, hjN⟩ : ∃ j : ℕ, lam j ≤ δ ∧ 80 * C < (j : ℝ) :=
      ⟨max j0 N, (hanti j0 _ (le_max_left _ _)).trans hj0,
        lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right j0 N))⟩
    have hl := hpos j
    have haj := ha j
    rcases le_total (ω (lam j)) (ω (-lam j)) with hside | hside
    · obtain ⟨h, hh, hbig⟩ := S.exists_big_increment x j 1 (Or.inl rfl)
      have hhpos : 0 < h ∧ h ≤ lam j / 2 := by
        rcases hh with rfl | rfl <;> constructor <;> linarith
      have hsymeq : sym ω (lam j) = ω (lam j) := min_eq_left hside
      have hφh : φ h ≤ φ (lam j) := hφ.mono_right h (lam j) hhpos.1 (by linarith)
      have hrat := hratio j (lam j) hl.ne' (by rw [abs_of_pos hl])
      have hφpos := hφ.pos h hhpos.1.ne'
      have hφl := hφ.pos (lam j) hl.ne'
      apply H h hhpos.1.ne' (by rw [abs_of_pos hhpos.1]; linarith)
      rw [lt_div_iff₀ hφpos]
      rw [le_div_iff₀ hφl] at hrat
      have k1 : (j : ℝ) * φ h ≤ j * φ (lam j) :=
        mul_le_mul_of_nonneg_left hφh (Nat.cast_nonneg j)
      have k2 : 80 * C * φ h < j * φ h := mul_lt_mul_of_pos_right hjN hφpos
      rw [haj, hsymeq] at hbig
      linarith
    · obtain ⟨h, hh, hbig⟩ := S.exists_big_increment x j (-1) (Or.inr rfl)
      have hhneg : h < 0 ∧ -(lam j / 2) ≤ h := by
        rcases hh with rfl | rfl <;> constructor <;> linarith
      have hsymeq : sym ω (lam j) = ω (-lam j) := min_eq_right hside
      have hφh : φ h ≤ φ (-lam j) := by
        have := hφ.mono_left (-h) (lam j) (by linarith) (by linarith)
        rwa [neg_neg] at this
      have hrat := hratio j (-lam j) (neg_ne_zero.mpr hl.ne') (by rw [abs_neg, abs_of_pos hl])
      have hφpos := hφ.pos h hhneg.1.ne
      have hφl := hφ.pos (-lam j) (neg_ne_zero.mpr hl.ne')
      apply H h hhneg.1.ne (by rw [abs_of_neg hhneg.1]; linarith)
      rw [lt_div_iff₀ hφpos]
      rw [le_div_iff₀ hφl] at hrat
      have k1 : (j : ℝ) * φ h ≤ j * φ (-lam j) :=
        mul_le_mul_of_nonneg_left hφh (Nat.cast_nonneg j)
      have k2 : 80 * C * φ h < j * φ h := mul_lt_mul_of_pos_right hjN hφpos
      rw [haj, hsymeq] at hbig
      linarith

theorem hypotheses : type_of% scottish_book_57.variants.hypotheses := by
  have hc : Tendsto (fun h : ℝ ↦ √|h|) (𝓝[≠] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.comp continuous_abs).tendsto 0
    simp only [Function.comp_apply, abs_zero, Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ⟨⟨fun h hh ↦ Real.sqrt_pos.mpr (abs_pos.mpr hh), fun s t hs hst ↦ ?_,
    fun s t hs hst ↦ ?_, hc⟩, ⟨fun h hh ↦ abs_pos.mpr hh, fun s t hs hst ↦ ?_,
    fun s t hs hst ↦ ?_, ?_⟩, ?_⟩
  · rw [abs_of_pos hs, abs_of_pos (hs.trans_le hst)]
    exact Real.sqrt_le_sqrt hst
  · rw [abs_neg, abs_neg, abs_of_pos hs, abs_of_pos (hs.trans_le hst)]
    exact Real.sqrt_le_sqrt hst
  · rw [abs_of_pos hs, abs_of_pos (hs.trans_le hst)]
    exact hst
  · rw [abs_neg, abs_neg, abs_of_pos hs, abs_of_pos (hs.trans_le hst)]
    exact hst
  · have h := continuous_abs.tendsto (0 : ℝ)
    rw [abs_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have hpos : Tendsto (fun h : ℝ ↦ √|h|) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc, eventually_mem_nhdsWithin.mono fun h hh ↦
        Real.sqrt_pos.mpr (abs_pos.mpr hh)⟩
    have h := tendsto_inv_nhdsGT_zero.comp hpos
    refine h.congr fun x ↦ ?_
    rw [Function.comp_apply, Real.sqrt_div_self]

end Funktor.Open.P57
