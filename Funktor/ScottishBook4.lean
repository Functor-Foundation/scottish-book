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
import FormalConjectures.ScottishBook.«4»
import FormalConjecturesForMathlib.Probability.StrongLaw.Bounded

/-!
# Scottish Book entry 4: almost every subsequence keeps the Cesàro limit

Proof of `ScottishBook4.scottish_book_4` (Schreier's theorem, argument in our words). Let
`bₙ ∈ {0, 1}` be the indicator of `n` being chosen (fair independent coins). By the strong law for
bounded independent centred variables (`ProbabilityTheory.ae_tendsto_avg_zero_of_bounded`, applied
to `(bₙ - 1/2) ξₙ` and to `bₙ - 1/2`), almost surely `(1/N) Σ_{n<N} bₙ ξₙ → L/2` and
`(1/N) Σ_{n<N} bₙ → 1/2`. In particular infinitely many indices are chosen, and the average of the
first `k + 1` chosen terms is the ratio of the two sums at `N = n_k + 1` (indices from `0`), which
tends to `L`.
-/

open ScottishBook4

namespace Funktor.ScottishBook4

open MeasureTheory ProbabilityTheory Filter Topology Finset

/-- Summing along the chosen indices. -/
lemma sum_ite_eq_sum_nth (q : ℕ → Prop) [DecidablePred q] (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, (if q n then f n else 0) = ∑ j ∈ range (Nat.count q N), f (Nat.nth q j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.count_succ]
    by_cases h : q N
    · simp only [h, if_true]
      rw [sum_range_succ, Nat.nth_count h]
    · simp [h]

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

instance : IsProbabilityMeasure randomSubset := by
  unfold randomSubset
  infer_instance

lemma integral_coord (g : Bool → ℝ) (n : ℕ) :
    ∫ ω, g (ω n) ∂randomSubset = (g true + g false) / 2 := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ coin) n
  rw [← integral_map (measurable_pi_apply n).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]
  rw [randomSubset, hmap, coin, PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply]
  ring

/-- The strong law for one family `g n (ω n)`. -/
lemma ae_avg (g : ℕ → Bool → ℝ) {C : ℝ} (hC : ∀ n c, |g n c| ≤ C)
    (hmean : ∀ n, g n true + g n false = 0) :
    ∀ᵐ ω ∂randomSubset, Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, g n (ω n)) / N) atTop (𝓝 0) := by
  have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → Bool) ↦ ω n) randomSubset :=
    iIndepFun_infinitePi (P := fun _ ↦ coin) (X := fun _ ↦ (id : Bool → Bool))
      fun _ ↦ measurable_id
  have hpair : Pairwise fun i j ↦
      IndepFun (fun ω : ℕ → Bool ↦ g i (ω i)) (fun ω ↦ g j (ω j)) randomSubset :=
    fun i j hij ↦ (hind.indepFun hij).comp (φ := g i) (ψ := g j) Measurable.of_discrete
      Measurable.of_discrete
  have hmean' : ∀ i, ∫ ω, g i (ω i) ∂randomSubset = 0 := fun i ↦ by
    rw [integral_coord, hmean, zero_div]
  have hm : ∀ n, Measurable fun ω : ℕ → Bool ↦ g n (ω n) := fun n ↦
    (Measurable.of_discrete).comp (measurable_pi_apply n)
  exact ae_tendsto_avg_zero_of_bounded (μ := randomSubset) (C := C) (Y := fun n ω ↦ g n (ω n)) hm
    hpair (fun n ω ↦ hC n (ω n)) hmean'

theorem scottish_book_4 : type_of% ScottishBook4.scottish_book_4 := by
  intro ξ L hb hξ
  obtain ⟨C, hC⟩ := hb
  have hA := ae_avg (fun n c ↦ ((if c then 1 else 0) - 1 / 2) * ξ n) (C := C)
    (fun n c ↦ by
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, one_div, zero_sub, neg_mul, abs_neg, abs_mul,
          abs_inv, Nat.abs_ofNat]
        linarith [hC n, abs_nonneg (ξ n)]
      · simp only [↓reduceIte, one_div, abs_mul]
        linarith [hC n, abs_nonneg (ξ n)])
    (fun n ↦ by simp only [↓reduceIte, one_div, Bool.false_eq_true, zero_sub, neg_mul]; ring)
  have hB := ae_avg (fun _ c ↦ (if c then (1 : ℝ) else 0) - 1 / 2) (C := 1)
    (fun n c ↦ by cases c <;> norm_num)
    (fun n ↦ by norm_num)
  filter_upwards [hA, hB] with ω hωA hωB
  set q : ℕ → Prop := fun n ↦ ω n = true with hq
  set U : ℕ → ℝ := fun N ↦ ∑ n ∈ range N, (if q n then ξ n else 0) with hU
  set T : ℕ → ℝ := fun N ↦ ∑ n ∈ range N, (if q n then (1 : ℝ) else 0) with hT
  have hTcount : ∀ N, T N = Nat.count q N := fun N ↦ by
    rw [hT]
    dsimp only
    rw [sum_ite_eq_sum_nth q (fun _ ↦ 1) N]
    simp
  have hUlim : Tendsto (fun N : ℕ ↦ U N / N) atTop (𝓝 (L / 2)) := by
    have h := hωA.add (hξ.const_mul (1 / 2))
    rw [zero_add, show (1 / 2 : ℝ) * L = L / 2 by ring] at h
    refine h.congr fun N ↦ ?_
    simp only [cesaro, hU, hq]
    rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
    congr 2
    funext n
    cases ω n
    · simp
    · simp only [↓reduceIte, one_div]
      ring
  have hTlim : Tendsto (fun N : ℕ ↦ T N / N) atTop (𝓝 (1 / 2)) := by
    have h := hωB.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [hT, hq]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  -- infinitely many chosen indices
  have hinf : (Set.ofPred q).Infinite := by
    intro hfin
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ N, Nat.count q N ≤ K := ⟨hfin.toFinset.card, fun N ↦ by
      rw [Nat.count_eq_card_filter_range]
      exact card_le_card fun n hn ↦ by simpa using (mem_filter.mp hn).2⟩
    have h0 : Tendsto (fun N : ℕ ↦ T N / N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N ↦ by rw [hTcount]; positivity) (fun N ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
      rw [hTcount]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hK N) (Nat.cast_nonneg N)
    have := tendsto_nhds_unique hTlim h0
    norm_num at this
  -- the ratio `U / T` tends to `L`
  have hF : Tendsto (fun N : ℕ ↦ U N / T N) atTop (𝓝 L) := by
    have h := hUlim.div hTlim (by norm_num)
    rw [show L / 2 / (1 / 2) = L by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    change U N / N / (T N / N) = U N / T N
    rw [div_div_div_cancel_right₀ hN0]
  have hsub : ∀ k : ℕ, cesaro (fun k ↦ ξ (Nat.nth q k)) (k + 1) =
      U (Nat.nth q k + 1) / T (Nat.nth q k + 1) := by
    intro k
    have hc : Nat.count q (Nat.nth q k + 1) = k + 1 := by
      exact Nat.count_nth_succ_of_infinite hinf k
    rw [hTcount, hc, cesaro]
    simp only [hU]
    rw [sum_ite_eq_sum_nth q ξ, hc]
  have hlim : Tendsto (fun k : ℕ ↦ cesaro (fun k ↦ ξ (Nat.nth q k)) (k + 1)) atTop (𝓝 L) := by
    simp_rw [hsub]
    exact hF.comp ((tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono hinf).tendsto_atTop)
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

/- ### Biased coin -/

section Biased

open unitInterval

lemma integral_coord_biased (p : I) (g : Bool → ℝ) (n : ℕ) :
    ∫ ω, g (ω n) ∂biasedSubset p = p * g true + (1 - p) * g false := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliMeasure true false p) n
  rw [← integral_map (measurable_pi_apply n).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable]
  rw [biasedSubset, hmap, integral_bernoulliMeasure]
  simp [smul_eq_mul]

/-- The strong law for one family `g n (ω n)` under the biased coin. -/
lemma ae_avg_biased (p : I) (g : ℕ → Bool → ℝ) {C : ℝ} (hC : ∀ n c, |g n c| ≤ C)
    (hmean : ∀ n, p * g n true + (1 - p) * g n false = 0) :
    ∀ᵐ ω ∂biasedSubset p, Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, g n (ω n)) / N) atTop (𝓝 0) := by
  have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → Bool) ↦ ω n) (biasedSubset p) :=
    iIndepFun_infinitePi (P := fun _ ↦ bernoulliMeasure true false p)
      (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ measurable_id
  have hpair : Pairwise fun i j ↦
      IndepFun (fun ω : ℕ → Bool ↦ g i (ω i)) (fun ω ↦ g j (ω j)) (biasedSubset p) :=
    fun i j hij ↦ (hind.indepFun hij).comp (φ := g i) (ψ := g j) Measurable.of_discrete
      Measurable.of_discrete
  have hmean' : ∀ i, ∫ ω, g i (ω i) ∂biasedSubset p = 0 := fun i ↦ by
    rw [integral_coord_biased, hmean]
  have hm : ∀ n, Measurable fun ω : ℕ → Bool ↦ g n (ω n) := fun n ↦
    (Measurable.of_discrete).comp (measurable_pi_apply n)
  have : IsProbabilityMeasure (biasedSubset p) := by unfold biasedSubset; infer_instance
  exact ae_tendsto_avg_zero_of_bounded (μ := biasedSubset p) (C := C)
    (Y := fun n ω ↦ g n (ω n)) hm hpair (fun n ω ↦ hC n (ω n)) hmean'

/-- Scottish Book entry 4, biased coin (same argument with `bₙ - p` in place of `bₙ - 1/2`). -/
theorem scottish_book_4_biased : type_of% ScottishBook4.scottish_book_4.variants.biased := by
  intro p hp ξ L hb hξ
  obtain ⟨C, hC⟩ := hb
  have hp0 : (0 : ℝ) < p := hp
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hp0' : (0 : ℝ) ≤ p := p.2.1
  have hA := ae_avg_biased p (fun n c ↦ ((if c then 1 else 0) - p) * ξ n) (C := C)
    (fun n c ↦ by
      rw [abs_mul]
      have : |(if c then (1 : ℝ) else 0) - p| ≤ 1 := by
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hp0']
          exact hp1
        · simp only [↓reduceIte]
          rw [abs_of_nonneg (by linarith)]
          linarith
      nlinarith [hC n, abs_nonneg (ξ n), abs_nonneg ((if c then (1 : ℝ) else 0) - p)])
    (fun n ↦ by simp only [↓reduceIte, Bool.false_eq_true]; ring)
  have hB := ae_avg_biased p (fun _ c ↦ (if c then (1 : ℝ) else 0) - p) (C := 1)
    (fun n c ↦ by
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hp0']
        exact hp1
      · simp only [↓reduceIte]
        rw [abs_of_nonneg (by linarith)]
        linarith)
    (fun n ↦ by simp only [↓reduceIte, Bool.false_eq_true]; ring)
  filter_upwards [hA, hB] with ω hωA hωB
  set q : ℕ → Prop := fun n ↦ ω n = true with hq
  set U : ℕ → ℝ := fun N ↦ ∑ n ∈ range N, (if q n then ξ n else 0) with hU
  set T : ℕ → ℝ := fun N ↦ ∑ n ∈ range N, (if q n then (1 : ℝ) else 0) with hT
  have hTcount : ∀ N, T N = Nat.count q N := fun N ↦ by
    rw [hT]
    dsimp only
    rw [sum_ite_eq_sum_nth q (fun _ ↦ 1) N]
    simp
  have hUlim : Tendsto (fun N : ℕ ↦ U N / N) atTop (𝓝 (p * L)) := by
    have h := hωA.add (hξ.const_mul (p : ℝ))
    rw [zero_add] at h
    refine h.congr fun N ↦ ?_
    simp only [cesaro, hU, hq]
    rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
    congr 2
    funext n
    cases ω n
    · simp
    · simp only [↓reduceIte]
      ring
  have hTlim : Tendsto (fun N : ℕ ↦ T N / N) atTop (𝓝 p) := by
    have h := hωB.add (tendsto_const_nhds (x := (p : ℝ)))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [hT, hq]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have hinf : (Set.ofPred q).Infinite := by
    intro hfin
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ N, Nat.count q N ≤ K := ⟨hfin.toFinset.card, fun N ↦ by
      rw [Nat.count_eq_card_filter_range]
      exact card_le_card fun n hn ↦ by simpa using (mem_filter.mp hn).2⟩
    have h0 : Tendsto (fun N : ℕ ↦ T N / N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N ↦ by rw [hTcount]; positivity) (fun N ↦ ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
      rw [hTcount]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hK N) (Nat.cast_nonneg N)
    exact hp0.ne' (tendsto_nhds_unique hTlim h0)
  have hF : Tendsto (fun N : ℕ ↦ U N / T N) atTop (𝓝 L) := by
    have h := hUlim.div hTlim hp0.ne'
    rw [mul_div_cancel_left₀ L hp0.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    change U N / N / (T N / N) = U N / T N
    rw [div_div_div_cancel_right₀ hN0]
  have hsub : ∀ k : ℕ, cesaro (fun k ↦ ξ (Nat.nth q k)) (k + 1) =
      U (Nat.nth q k + 1) / T (Nat.nth q k + 1) := by
    intro k
    have hc : Nat.count q (Nat.nth q k + 1) = k + 1 := Nat.count_nth_succ_of_infinite hinf k
    rw [hTcount, hc, cesaro]
    simp only [hU]
    rw [sum_ite_eq_sum_nth q ξ, hc]
  have hlim : Tendsto (fun k : ℕ ↦ cesaro (fun k ↦ ξ (Nat.nth q k)) (k + 1)) atTop (𝓝 L) := by
    simp_rw [hsub]
    exact hF.comp ((tendsto_add_atTop_nat 1).comp (Nat.nth_strictMono hinf).tendsto_atTop)
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

end Biased

end Funktor.ScottishBook4
