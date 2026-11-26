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
import Funktor.Open.P56.GeneralFamily
import FormalConjecturesForMathlib.Analysis.Normed.Module.HamelRank

/-!
# A Banach space has as many sequences as points

`mk_seq_le`: for a real Banach space `E`, `#(ℕ → E) ≤ #E`.

Let `S` be a maximal `1/2`-separated subset of the unit ball (`exists_net`). Every point of the
unit ball has a greedy expansion `∑ 2⁻ⁿ sₙ` with `sₙ ∈ S`, which gives an injection of `E` into
`ℕ → S` (`mk_le_mk_seq_net`); conversely `s ↦ ∑ 8⁻ⁿ sₙ` is an injection of `ℕ → S` into `E`
(`mk_seq_net_le`). Hence `#E = #S ^ ℵ₀`, and the claim follows.
-/

namespace Funktor.Open.P56

open Cardinal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem exists_net : ∃ S : Set E, (∀ s ∈ S, ‖s‖ ≤ 1) ∧
    (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 / 2 ≤ ‖s - s'‖) ∧
    ∀ y : E, ‖y‖ ≤ 1 → ∃ s ∈ S, ‖y - s‖ < 1 / 2 := by
  obtain ⟨m, hm⟩ := zorn_subset
    {T : Set E | (∀ s ∈ T, ‖s‖ ≤ 1) ∧ ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → 1 / 2 ≤ ‖s - s'‖} (by
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · rintro s ⟨t, ht, hst⟩
        exact (hc ht).1 s hst
      · rintro s ⟨t, ht, hst⟩ s' ⟨t', ht', hst'⟩ hne
        rcases hchain.total ht ht' with h | h
        · exact (hc ht').2 s (h hst) s' hst' hne
        · exact (hc ht).2 s hst s' (h hst') hne)
  refine ⟨m, hm.prop.1, hm.prop.2, fun y hy ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : insert y m ∈
      {T : Set E | (∀ s ∈ T, ‖s‖ ≤ 1) ∧ ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → 1 / 2 ≤ ‖s - s'‖} := by
    refine ⟨?_, ?_⟩
    · rintro s (rfl | hs)
      · exact hy
      · exact hm.prop.1 s hs
    · rintro s (rfl | hs) s' (rfl | hs') hne
      · exact absurd rfl hne
      · exact hcon s' hs'
      · rw [norm_sub_rev]
        exact hcon s hs
      · exact hm.prop.2 s hs s' hs' hne
  have hym : y ∈ m := hm.le_of_ge hins (Set.subset_insert y m) (Set.mem_insert y m)
  have := hcon y hym
  rw [sub_self, norm_zero] at this
  norm_num at this

/-- A bijection of the space onto its open unit ball, used only as an injection. -/
noncomputable def shrink (x : E) : E := (1 + ‖x‖)⁻¹ • x

theorem norm_shrink_le (x : E) : ‖shrink x‖ ≤ 1 := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [shrink, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hx, inv_mul_le_iff₀ hx]
  linarith

theorem shrink_injective : Function.Injective (shrink : E → E) := by
  intro x x' h
  unfold shrink at h
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hx' : 0 < 1 + ‖x'‖ := by positivity
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hx, abs_of_pos hx', inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff hx.ne' hx'.ne'] at hn
  have hnorm : ‖x‖ = ‖x'‖ := by linarith [mul_comm ‖x‖ ‖x'‖]
  rw [hnorm] at h
  exact smul_right_injective E (inv_ne_zero hx'.ne') h

theorem mk_le_mk_seq_net (S : Set E)
    (hcov : ∀ y : E, ‖y‖ ≤ 1 → ∃ s ∈ S, ‖y - s‖ < 1 / 2) : #E ≤ #(ℕ → ↥S) := by
  choose! σ hσS hσ using hcov
  obtain ⟨r, hr0, hrs⟩ : ∃ r : E → ℕ → E, (∀ x, r x 0 = x) ∧
      ∀ x n, r x (n + 1) = (2 : ℝ) • (r x n - σ (r x n)) :=
    ⟨fun x n ↦ Nat.rec x (fun _ y ↦ (2 : ℝ) • (y - σ y)) n, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hrn : ∀ x, ‖x‖ ≤ 1 → ∀ n, ‖r x n‖ ≤ 1 := by
    intro x hx n
    induction n with
    | zero => rw [hr0]; exact hx
    | succ n ih =>
      rw [hrs, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := hσ _ ih
      linarith
  refine mk_le_of_injective
    (f := fun x n ↦ (⟨σ (r (shrink x) n), hσS _ (hrn _ (norm_shrink_le x) n)⟩ : ↥S)) ?_
  intro x x' h
  apply shrink_injective
  have hcode : ∀ n, σ (r (shrink x) n) = σ (r (shrink x') n) :=
    fun n ↦ congrArg Subtype.val (congrFun h n)
  have hid : ∀ n, shrink x - shrink x' =
      (1 / 2 : ℝ) ^ n • (r (shrink x) n - r (shrink x') n) := by
    intro n
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      rw [hrs, hrs, hcode n, ← smul_sub, sub_sub_sub_cancel_right, smul_smul]
      have : (1 / 2 : ℝ) ^ (n + 1) * 2 = (1 / 2) ^ n := by
        rw [pow_succ]
        ring
      rw [this]
      exact ih
  by_contra hne
  have hpos : 0 < ‖shrink x - shrink x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ‖shrink x - shrink x'‖ / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 : ‖shrink x - shrink x'‖ ≤ (1 / 2) ^ n * 2 := by
    rw [hid n, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖r (shrink x) n - r (shrink x') n‖ ≤ ‖r (shrink x) n‖ + ‖r (shrink x') n‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hrn _ (norm_shrink_le x) n) (hrn _ (norm_shrink_le x') n)
      _ = 2 := by norm_num
  linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hn]

theorem mk_seq_net_le [CompleteSpace E] (S : Set E) (hb : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 / 2 ≤ ‖s - s'‖) : #(ℕ → ↥S) ≤ #E := by
  have hsum : ∀ s : ℕ → ↥S, Summable fun n ↦ (1 / 8 : ℝ) ^ n • (s n : E) := by
    intro s
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)) fun n ↦ ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_of_le_one_right (by positivity) (hb _ (s n).2)
  refine mk_le_of_injective (f := fun s : ℕ → ↥S ↦ ∑' n, (1 / 8 : ℝ) ^ n • (s n : E)) ?_
  intro s s' h
  by_contra hne
  have hex : ∃ n, s n ≠ s' n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, s n ≠ s' n ∧ ∀ k < n, s k = s' k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ not_not.mp (Nat.find_min hex hk)⟩
  have hd : Summable fun k ↦ (1 / 8 : ℝ) ^ k • ((s k : E) - (s' k : E)) := by
    refine ((hsum s).sub (hsum s')).congr fun k ↦ ?_
    rw [smul_sub]
  have h0 : ∑' k, (1 / 8 : ℝ) ^ k • ((s k : E) - (s' k : E)) = 0 := by
    have e : (fun k ↦ (1 / 8 : ℝ) ^ k • ((s k : E) - (s' k : E))) =
        fun k ↦ (1 / 8 : ℝ) ^ k • (s k : E) - (1 / 8 : ℝ) ^ k • (s' k : E) := by
      funext k
      rw [smul_sub]
    simp only at h
    rw [e, (hsum s).tsum_sub (hsum s'), h, sub_self]
  rw [← hd.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by
      rw [hmin k (Finset.mem_range.mp hk), sub_self, smul_zero]), zero_add] at h0
  have hmain : (1 / 8 : ℝ) ^ n * (1 / 2) ≤ ‖(1 / 8 : ℝ) ^ n • ((s n : E) - (s' n : E))‖ := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_mul_of_nonneg_left
      (hsep _ (s n).2 _ (s' n).2 fun hh ↦ hn (Subtype.ext hh)) (by positivity)
  have htail : ‖∑' k, (1 / 8 : ℝ) ^ (k + (n + 1)) •
      ((s (k + (n + 1)) : E) - (s' (k + (n + 1)) : E))‖ ≤
      2 * (1 / 8) ^ (n + 1) * (1 - 1 / 8)⁻¹ := by
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (2 * (1 / 8 : ℝ) ^ (n + 1))) fun k ↦ ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), pow_add]
    have hle : ‖(s (k + (n + 1)) : E) - (s' (k + (n + 1)) : E)‖ ≤ 2 :=
      (norm_sub_le _ _).trans
        (by linarith [hb _ (s (k + (n + 1))).2, hb _ (s' (k + (n + 1))).2])
    have hp : (0 : ℝ) ≤ (1 / 8) ^ k * (1 / 8) ^ (n + 1) := by positivity
    nlinarith
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hmain
  have e2 : (2 : ℝ) * (1 / 8) ^ (n + 1) * (1 - 1 / 8)⁻¹ = (1 / 8) ^ n * (2 / 7) := by
    rw [pow_succ]
    norm_num
    ring
  have hp : (0 : ℝ) < (1 / 8) ^ n := by positivity
  nlinarith

theorem mk_seq_le [CompleteSpace E] : #(ℕ → E) ≤ #E := by
  obtain ⟨S, hb, hsep, hcov⟩ := exists_net (E := E)
  have h1 := mk_le_mk_seq_net S hcov
  have h2 := mk_seq_net_le S hb hsep
  rw [← power_def, mk_nat] at h1 h2 ⊢
  calc #E ^ ℵ₀ ≤ (#↥S ^ ℵ₀) ^ ℵ₀ := power_le_power_right h1
    _ = #↥S ^ ℵ₀ := by rw [← power_mul, aleph0_mul_aleph0]
    _ ≤ #E := h2

end Funktor.Open.P56
