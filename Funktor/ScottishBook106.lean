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
import FormalConjectures.ScottishBook.«106»

/-!
# Scottish Book Problem 106: sums of rearrangements need not form a segment

Proof of `ScottishBook106.scottish_book_106` in `L²(ℝ)` by Israel Halperin's counterexample from the
commentary of Mauldin and Beyer (Mauldin 2015, p. 191), with the terms `± 1_{[0,1)}` dropped and our
own heap indexing. Dyadic subintervals of `[0, 1)`
are indexed as in a binary heap: node `1` is `[0, 1)` and node `h` has children `2h`, `2h + 1`
(its two halves). Let `e h` be the indicator of node `h`, so `e h = e (2h) + e (2h + 1)` and
`‖e h‖² ≤ 2 / (h + 1)`. The terms are `± e h` for all nodes `h ≥ 2`.
* Ordered as `e h, -e h, e (h + 1), -e (h + 1), …` the partial sums are `0` or `e h`: the sum is
  `0`.
* Ordered as `e 2, e 3` followed by the blocks `-e h, e (2h), e (2h + 1)`, each block sums to `0`
  and the partial sums stay within `‖e h‖ + ‖e (2h + 1)‖` of `e 2 + e 3 = 1_{[0,1)}`: the sum is
  `1_{[0,1)}`.
All partial sums are integer-valued almost everywhere, and so is every limit in `L²` (a subsequence
converges almost everywhere). Hence `½ · 1_{[0,1)}`, the midpoint of the two sums, is not the sum of
any rearrangement.
-/

open ScottishBook106

namespace Funktor.ScottishBook106

open MeasureTheory Filter Topology Set

-- ### Dyadic intervals in heap order

/-- The left endpoint and the length of the dyadic interval with heap index `h`. -/
noncomputable def iv (h : ℕ) : ℝ × ℝ :=
  if hh : h ≤ 1 then (0, 1) else
    if h % 2 = 0 then ((iv (h / 2)).1, (iv (h / 2)).2 / 2)
    else ((iv (h / 2)).1 + (iv (h / 2)).2 / 2, (iv (h / 2)).2 / 2)
termination_by h
decreasing_by all_goals omega

lemma iv_le_one {h : ℕ} (hh : h ≤ 1) : iv h = (0, 1) := by
  rw [iv, dif_pos hh]

lemma iv_two_mul {h : ℕ} (hh : 1 ≤ h) : iv (2 * h) = ((iv h).1, (iv h).2 / 2) := by
  rw [iv, dif_neg (by omega), if_pos (by omega), show 2 * h / 2 = h by omega]

lemma iv_two_mul_add_one {h : ℕ} (hh : 1 ≤ h) :
    iv (2 * h + 1) = ((iv h).1 + (iv h).2 / 2, (iv h).2 / 2) := by
  rw [iv, dif_neg (by omega), if_neg (by omega), show (2 * h + 1) / 2 = h by omega]

lemma iv_spec (h : ℕ) : 0 < (iv h).2 ∧ (iv h).2 * ((h : ℝ) + 1) ≤ 2 ∧ 0 ≤ (iv h).1 ∧
    (iv h).1 + (iv h).2 ≤ 1 := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    by_cases hh : h ≤ 1
    · rw [iv_le_one hh]
      have : (h : ℝ) ≤ 1 := by exact_mod_cast hh
      refine ⟨one_pos, by linarith, le_rfl, by norm_num⟩
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' h
      · have hm : 1 ≤ m := by omega
        obtain ⟨h1, h2, h3, h4⟩ := ih m (by omega)
        rw [iv_two_mul hm]
        push_cast
        refine ⟨by positivity, by nlinarith, h3, by linarith⟩
      · have hm : 1 ≤ m := by omega
        obtain ⟨h1, h2, h3, h4⟩ := ih m (by omega)
        rw [iv_two_mul_add_one hm]
        push_cast
        refine ⟨by positivity, by nlinarith, by positivity, by linarith⟩

/-- The dyadic interval with heap index `h`. -/
def S (h : ℕ) : Set ℝ := Ico (iv h).1 ((iv h).1 + (iv h).2)

lemma volume_S (h : ℕ) : volume (S h) = ENNReal.ofReal (iv h).2 := by
  rw [S, Real.volume_Ico]
  congr 1
  ring

lemma S_split {h : ℕ} (hh : 1 ≤ h) : S h = S (2 * h) ∪ S (2 * h + 1) := by
  have := (iv_spec h).1
  rw [S, S, S, iv_two_mul hh, iv_two_mul_add_one hh]
  dsimp only
  rw [show (iv h).1 + (iv h).2 / 2 + (iv h).2 / 2 = (iv h).1 + (iv h).2 by ring,
    Ico_union_Ico_eq_Ico (by linarith) (by linarith)]

lemma S_disjoint {h : ℕ} (hh : 1 ≤ h) : Disjoint (S (2 * h)) (S (2 * h + 1)) := by
  rw [S, S, iv_two_mul hh, iv_two_mul_add_one hh]
  exact Ico_disjoint_Ico_same

-- ### Indicator functions in `L²`

/-- The indicator of the dyadic interval `h`. -/
noncomputable def e (h : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := S h) (by unfold S; exact measurableSet_Ico)
    (by rw [volume_S]; exact ENNReal.ofReal_ne_top) (1 : ℝ)

lemma coeFn_e (h : ℕ) : e h =ᵐ[volume] (S h).indicator fun _ ↦ (1 : ℝ) := by
  unfold e
  exact indicatorConstLp_coeFn

lemma e_split {h : ℕ} (hh : 1 ≤ h) : e h = e (2 * h) + e (2 * h + 1) := by
  apply Lp.ext
  filter_upwards [coeFn_e h, coeFn_e (2 * h), coeFn_e (2 * h + 1),
    Lp.coeFn_add (e (2 * h)) (e (2 * h + 1))] with x h0 h1 h2 h3
  rw [h0, h3, Pi.add_apply, h1, h2, S_split hh, indicator_union_of_disjoint (S_disjoint hh)]

lemma norm_e_le (h : ℕ) : ‖e h‖ ≤ (2 / ((h : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  rw [e, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
    measureReal_def, volume_S, ENNReal.toReal_ofReal (iv_spec h).1.le]
  apply Real.rpow_le_rpow (iv_spec h).1.le _ (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  exact (iv_spec h).2.1

lemma tendsto_norm_e {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ ‖e (f k)‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k ↦ 2 / ((f k : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop.comp hf).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    exact this.const_div_atTop 2
  have h2 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp h1
  rw [Real.zero_rpow (by norm_num)] at h2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_e_le (f k)) h2

-- ### Integer-valued functions

/-- `f` takes integer values almost everywhere. -/
def IsInt (f : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ x ∂volume, f x ∈ range ((↑) : ℤ → ℝ)

lemma isInt_e (h : ℕ) : IsInt (e h) := by
  filter_upwards [coeFn_e h] with x hx
  rw [hx]
  by_cases hxS : x ∈ S h
  · exact ⟨1, by simp [indicator_of_mem hxS]⟩
  · exact ⟨0, by simp [indicator_of_notMem hxS]⟩

lemma isInt_neg {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : IsInt f) : IsInt (-f) := by
  filter_upwards [hf, Lp.coeFn_neg f] with x ⟨n, hn⟩ hx
  rw [hx, Pi.neg_apply, ← hn]
  exact ⟨-n, by push_cast; ring⟩

lemma isInt_add {f g : Lp ℝ 2 (volume : Measure ℝ)} (hf : IsInt f) (hg : IsInt g) :
    IsInt (f + g) := by
  filter_upwards [hf, hg, Lp.coeFn_add f g] with x ⟨n, hn⟩ ⟨m, hm⟩ hx
  rw [hx, Pi.add_apply, ← hn, ← hm]
  exact ⟨n + m, by push_cast; ring⟩

lemma isInt_zero : IsInt (0 : Lp ℝ 2 (volume : Measure ℝ)) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
  rw [hx]
  exact ⟨0, by simp⟩

lemma isInt_sum (f : ℕ → Lp ℝ 2 (volume : Measure ℝ)) (hf : ∀ i, IsInt (f i)) (N : ℕ) :
    IsInt (∑ i ∈ Finset.range N, f i) := by
  induction N with
  | zero => simpa using isInt_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact isInt_add ih (hf N)

lemma isInt_of_tendsto {f : ℕ → Lp ℝ 2 (volume : Measure ℝ)} {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : ∀ n, IsInt (f n)) (h : Tendsto f atTop (𝓝 g)) : IsInt g := by
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.mpr hf] with x hx hx'
  exact Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hx
    (Eventually.of_forall fun i ↦ hx' (ns i))

lemma not_isInt_half : ¬ IsInt ((1 / 2 : ℝ) • e 1) := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∉ range ((↑) : ℤ → ℝ) := by
    rintro ⟨n, hn⟩
    have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; rw [hn]; norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  have hae : ∀ᵐ x ∂volume, x ∉ S 1 := by
    filter_upwards [h, Lp.coeFn_smul (1 / 2 : ℝ) (e 1), coeFn_e 1] with x hx h1 h2 hxS
    rw [h1, Pi.smul_apply, h2, indicator_of_mem hxS, smul_eq_mul, mul_one] at hx
    exact hhalf hx
  have h0 : volume (S 1) = 0 := measure_eq_zero_iff_ae_notMem.mpr hae
  rw [volume_S, iv_le_one le_rfl] at h0
  simp at h0

-- ### The two orderings

/-- The terms: `(k, false) ↦ e (k + 2)` and `(k, true) ↦ -e (k + 2)`. -/
noncomputable def term (p : ℕ × Bool) : Lp ℝ 2 (volume : Measure ℝ) :=
  if p.2 then -e (p.1 + 2) else e (p.1 + 2)

lemma isInt_term (p : ℕ × Bool) : IsInt (term p) := by
  unfold term
  split_ifs
  · exact isInt_neg (isInt_e _)
  · exact isInt_e _

/-- Pairs `e h, -e h`. -/
def eA : ℕ ≃ ℕ × Bool where
  toFun i := (i / 2, decide (i % 2 = 1))
  invFun p := 2 * p.1 + if p.2 then 1 else 0
  left_inv i := by
    dsimp only
    by_cases h : i % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  right_inv p := by
    obtain ⟨k, b⟩ := p
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      constructor
      · omega
      · simp
    · simp only [↓reduceIte, Prod.mk.injEq]
      constructor
      · omega
      · simp

/-- Position `i` of the second ordering: `e 2, e 3`, then blocks `-e h, e (2h), e (2h + 1)`. -/
def fB (i : ℕ) : ℕ × Bool :=
  if i < 2 then (i, false) else if (i - 2) % 3 = 0 then ((i - 2) / 3, true)
    else if (i - 2) % 3 = 1 then (2 * ((i - 2) / 3) + 2, false)
    else (2 * ((i - 2) / 3) + 3, false)

/-- The inverse of `fB`. -/
def gB (p : ℕ × Bool) : ℕ :=
  if p.2 then 2 + 3 * p.1 else if p.1 < 2 then p.1
    else 2 + 3 * ((p.1 - 2) / 2) + 1 + (p.1 - 2) % 2

/-- The second ordering. -/
def eB : ℕ ≃ ℕ × Bool where
  toFun := fB
  invFun := gB
  left_inv i := by
    unfold fB
    split_ifs with h1 h2 h3
    · simp [gB, h1]
    · simp only [gB, ↓reduceIte]
      omega
    · simp only [gB, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    · simp only [gB, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  right_inv p := by
    obtain ⟨k, b⟩ := p
    cases b
    · simp only [gB, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · simp [fB, h]
      · unfold fB
        rw [if_neg (by omega), if_neg (by omega)]
        split_ifs <;> (simp only [Prod.mk.injEq, and_true]; omega)
    · simp only [gB, ↓reduceIte]
      unfold fB
      rw [if_neg (by omega), if_pos (by omega), show (2 + 3 * k - 2) / 3 = k by omega]

lemma partial_A (k : ℕ) : (∑ i ∈ Finset.range (2 * k), term (eA i)) = 0 ∧
    (∑ i ∈ Finset.range (2 * k + 1), term (eA i)) = e (k + 2) := by
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp [eA, term]
  | succ k ih =>
    have h1 : eA (2 * k + 1) = (k, true) := by
      simp only [eA, Equiv.coe_fn_mk, Prod.mk.injEq]
      constructor
      · omega
      · simp
    have h2 : eA (2 * (k + 1)) = (k + 1, false) := by
      simp only [eA, Equiv.coe_fn_mk, Prod.mk.injEq]
      constructor
      · omega
      · simp
    have hA : ∑ i ∈ Finset.range (2 * (k + 1)), term (eA i) = 0 := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, ih.2, h1, term]
      simp
    refine ⟨hA, ?_⟩
    rw [Finset.sum_range_succ, hA, h2, term]
    simp

lemma partial_B (k : ℕ) :
    (∑ i ∈ Finset.range (2 + 3 * k), term (eB i)) = e 1 ∧
    (∑ i ∈ Finset.range (2 + 3 * k + 1), term (eB i)) = e 1 - e (k + 2) ∧
    (∑ i ∈ Finset.range (2 + 3 * k + 2), term (eB i)) = e 1 - e (2 * k + 5) := by
  have hb0 : ∀ k, eB (2 + 3 * k) = (k, true) := fun k ↦ by
    show fB _ = _
    unfold fB
    rw [if_neg (by omega), if_pos (by omega), show (2 + 3 * k - 2) / 3 = k by omega]
  have hb1 : ∀ k, eB (2 + 3 * k + 1) = (2 * k + 2, false) := fun k ↦ by
    show fB _ = _
    unfold fB
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (2 + 3 * k + 1 - 2) / 3 = k by omega]
  have hb2 : ∀ k, eB (2 + 3 * k + 2) = (2 * k + 3, false) := fun k ↦ by
    show fB (2 + 3 * k + 2) = (2 * k + 3, false)
    unfold fB
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show (2 + 3 * k + 2 - 2) / 3 = k by omega]
  have hsplit : ∀ k, e (k + 2) = e (2 * k + 4) + e (2 * k + 5) := fun k ↦ by
    rw [e_split (by omega : 1 ≤ k + 2)]
    congr 2
  have hfirst : ∀ k, (∑ i ∈ Finset.range (2 + 3 * k), term (eB i)) = e 1 := by
    intro k
    induction k with
    | zero =>
      have h01 : eB 0 = (0, false) := by show fB 0 = _; simp [fB]
      have h11 : eB 1 = (1, false) := by show fB 1 = _; simp [fB]
      simp only [Nat.mul_zero, Nat.add_zero, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, h01, h11, term]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [e_split le_rfl]
    | succ k ih =>
      rw [show 2 + 3 * (k + 1) = 2 + 3 * k + 2 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, hb0, hb1, hb2, term, term, term]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hsplit k, show 2 * k + 2 + 2 = 2 * k + 4 by ring, show 2 * k + 3 + 2 = 2 * k + 5 by ring]
      abel
  refine ⟨hfirst k, ?_, ?_⟩
  · rw [Finset.sum_range_succ, hfirst, hb0, term]
    simp [sub_eq_add_neg]
  · rw [show 2 + 3 * k + 2 = 2 + 3 * k + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, hfirst, hb0, show 2 + 3 * k + 1 = 2 + 3 * k + 1 from rfl, hb1, term,
      term]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hsplit k, show 2 * k + 2 + 2 = 2 * k + 4 by ring]
    abel

lemma tendsto_A : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, term (eA i)) atTop (𝓝 0) := by
  have hb := tendsto_norm_e (f := fun N ↦ N / 2 + 2)
    ((tendsto_add_atTop_nat 2).comp (Nat.tendsto_div_const_atTop two_ne_zero))
  refine squeeze_zero_norm (fun N ↦ ?_) hb
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [(partial_A k).1, norm_zero]
    exact norm_nonneg _
  · rw [(partial_A k).2, show (2 * k + 1) / 2 + 2 = k + 2 by omega]

lemma tendsto_B : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, term (eB i)) atTop (𝓝 (e 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun N : ℕ ↦ (2 / (((N - 2) / 3 : ℕ) + 3 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 / (((N - 2) / 3 : ℕ) + 3 : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by norm_num : 3 ≠ 0)
        |>.comp (tendsto_sub_atTop_nat 2))).atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
      exact this.const_div_atTop 2
    have h2 := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp h1
    rwa [Real.zero_rpow (by norm_num)] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 2] with N hN
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ N = 2 + 3 * k + r := ⟨(N - 2) / 3, (N - 2) % 3, by omega,
    by omega⟩
  have hk : (2 + 3 * k + r - 2) / 3 = k := by omega
  rw [hk]
  have hmono : ∀ h : ℕ, k + 2 ≤ h → ‖e h‖ ≤ (2 / ((k : ℝ) + 3)) ^ (1 / 2 : ℝ) := fun h hh ↦
    (norm_e_le h).trans (Real.rpow_le_rpow (by positivity) (by
      have : (k : ℝ) + 2 ≤ h := by exact_mod_cast hh
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by norm_num))
  interval_cases r
  · rw [Nat.add_zero, (partial_B k).1, sub_self, norm_zero]
    positivity
  · rw [(partial_B k).2.1, sub_sub_cancel_left, norm_neg]
    exact hmono _ le_rfl
  · rw [(partial_B k).2.2, sub_sub_cancel_left, norm_neg]
    exact hmono _ (by omega)

theorem scottish_book_106 : type_of% ScottishBook106.scottish_book_106 := by
  intro h
  have hτ : ∀ N, ∑ i ∈ Finset.range N, (term ∘ eA) ((eB.trans eA.symm) i) =
      ∑ i ∈ Finset.range N, term (eB i) := fun N ↦ by simp
  obtain ⟨π, hπ⟩ := h (Lp ℝ 2 (volume : Measure ℝ)) (term ∘ eA) (Equiv.refl ℕ) (eB.trans eA.symm)
    0 (e 1) tendsto_A (by simpa only [hτ] using tendsto_B) (1 / 2)
  have hint := isInt_of_tendsto (fun N ↦ isInt_sum _ (fun i ↦ isInt_term _) N) hπ
  rw [smul_zero, zero_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hint
  exact not_isInt_half hint

end Funktor.ScottishBook106
