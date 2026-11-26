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
import FormalConjectures.ScottishBook.«161»
import FormalConjecturesForMathlib.Probability.Lacunary.Law

/-!
# Scottish Book Problem 161: proofs (Kac's theorem)

`tendsto_distr`: if `r` is super-increasing from some index `m` on, the distribution of `S_n / √n`
on `[0, 1]` tends to the Gaussian law with variance `1/2`. The laws converge weakly
(`Lacunary.tendsto_law` in the library: characteristic functions, Riesz products without
resonances, orthogonality, Taylor, Lévy's continuity theorem), and the portmanteau theorem gives
the distribution functions. This is the standard method of Riesz products (Salem and Zygmund) in
the case without resonances. The main statement (`r_k = 2^{k+1}`, super-increasing from `0`), the
example `r_k = 2^{(k+1)²}` and the variants (`r_n - ∑_{k<n} r_k → ∞` as in the 2015 edition, and
`r_{n+1} / r_n → ∞`; both super-increasing from some `m`) follow.
-/

namespace Funktor.ScottishBook161

open MeasureTheory Filter Topology Real Complex Finset Lacunary ProbabilityTheory
open scoped NNReal

theorem tendsto_distr {r : ℕ → ℕ} {m : ℕ} (hsup : ∀ n, SuperInc r (Ico m n)) (ω : ℝ) :
    Tendsto (_root_.ScottishBook161.distr r ω) atTop (𝓝 (_root_.ScottishBook161.gauss ω)) := by
  have hfm : ∀ n, Measurable fun x ↦ S r n x / Real.sqrt n :=
    fun n ↦ ((continuous_S r n).div_const _).measurable
  have hfront : Lacunary.gauss (frontier (Set.Iio ω)) = 0 := by
    rw [frontier_Iio, ProbabilityMeasure.null_iff_toMeasure_null]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num) Real.volume_singleton
  have hlim := (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (tendsto_law hsup) hfront)
  convert hlim using 1
  · funext n
    simp only [Function.comp_apply, ProbabilityMeasure.coeFn_def]
    rw [ENNReal.coe_toNNReal_eq_toReal, law_apply, Measure.map_apply (hfm n) measurableSet_Iio,
      Measure.restrict_apply ((hfm n) measurableSet_Iio)]
    unfold _root_.ScottishBook161.distr
    congr 2
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
    exact and_comm
  · congr 1
    simp only [ProbabilityMeasure.coeFn_def]
    rw [ENNReal.coe_toNNReal_eq_toReal]
    change _ = ((gaussianReal 0 (2⁻¹ : ℝ≥0)) (Set.Iio ω)).toReal
    rw [gaussianReal_apply_eq_integral 0 (by norm_num),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iio fun x _ ↦
        gaussianPDFReal_nonneg _ _ x), ← integral_Iic_eq_integral_Iio]
    unfold _root_.ScottishBook161.gauss
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
    rw [gaussianPDFReal_def]
    congr 2 <;> push_cast <;> ring_nf

/-- Super-increasing from `m` on, through the intervals `Ico m k`. -/
theorem superInc_of_forall {r : ℕ → ℕ} {m : ℕ}
    (h : ∀ k, m ≤ k → ∑ j ∈ Ico m k, r j < r k) (n : ℕ) : SuperInc r (Ico m n) := by
  intro k hk
  have hk' := mem_Ico.1 hk
  rw [show (Ico m n).filter (· < k) = Ico m k by ext j; simp only [mem_filter, mem_Ico]; omega]
  exact h k hk'.1

theorem sum_two_pow_lt (k : ℕ) : ∑ j ∈ range k, 2 ^ (j + 1) < 2 ^ (k + 1) := by
  have : ∑ j ∈ range k, 2 ^ (j + 1) + 2 = 2 ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_right_comm, ih]; ring
  omega

theorem scottish_book_161 : type_of% ScottishBook161.scottish_book_161 := fun ω ↦
  tendsto_distr (m := 0) (superInc_of_forall fun k _ ↦ by simpa using sum_two_pow_lt k) ω

theorem sum_two_pow_sq_lt (k : ℕ) : ∑ j ∈ range k, 2 ^ ((j + 1) ^ 2) < 2 ^ ((k + 1) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h : 2 * 2 ^ ((k + 1) ^ 2) ≤ 2 ^ ((k + 1 + 1) ^ 2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by ring_nf; omega)
    omega

theorem scottish_book_161_example : type_of% ScottishBook161.scottish_book_161.variants.example :=
  fun ω ↦ tendsto_distr (m := 0) (superInc_of_forall fun k _ ↦ by simpa using sum_two_pow_sq_lt k) ω

theorem scottish_book_161_largeGaps :
    type_of% ScottishBook161.scottish_book_161.variants.largeGaps := by
  intro r hgap ω
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hgap.eventually (eventually_ge_atTop (2 : ℝ)))
  have hpos : ∀ k, m ≤ k → 0 < r k := by
    intro k hk
    by_contra h0
    have h := hm k hk
    rw [show r k = 0 by omega] at h
    norm_num at h
  have h2 : ∀ k, m ≤ k → 2 * r k ≤ r (k + 1) := by
    intro k hk
    have h := hm k hk
    have hrk : (0 : ℝ) < r k := by exact_mod_cast hpos k hk
    rw [le_div_iff₀ hrk] at h
    exact_mod_cast h
  have hsum : ∀ k, m ≤ k → ∑ j ∈ Ico m k, r j < r k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hpos m le_rfl
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk]
      have := h2 k hk
      omega
  exact tendsto_distr (superInc_of_forall hsum) ω

theorem scottish_book_161_kac : type_of% ScottishBook161.scottish_book_161.variants.kac := by
  intro r hgap ω
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hgap.eventually (eventually_gt_atTop (0 : ℝ)))
  refine tendsto_distr (superInc_of_forall (m := m) fun k hk ↦ ?_) ω
  have h' : ∑ j ∈ range k, r j < r k := by
    have := sub_pos.1 (hm k hk)
    exact_mod_cast this
  rw [range_eq_Ico] at h'
  exact (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.zero_le m))).trans_lt h'

end Funktor.ScottishBook161
