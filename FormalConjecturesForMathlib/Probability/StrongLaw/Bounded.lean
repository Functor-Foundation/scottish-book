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

public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Moments.Variance

/-!
# A strong law of large numbers for bounded independent random variables

For uniformly bounded, pairwise independent, centred real random variables (not necessarily
identically distributed) the averages tend to `0` almost surely. The variance of the partial sum
`Sₙ` is at most `n C²`, so by Chebyshev and Borel–Cantelli `S_{m²} / m² → 0` almost surely, and
between consecutive squares the partial sums move by at most `2 m C`.

## Main statements

* `ProbabilityTheory.tendsto_avg_of_tendsto_avg_sq`: the deterministic step from squares to all `n`,
  via `ProbabilityTheory.abs_sum_range_le_abs_sum_range_sqrt_sq_add` (the partial sums between
  `⌊√n⌋²` and `n`).
* `ProbabilityTheory.ae_tendsto_avg_zero_of_bounded`: the strong law.
* `ProbabilityTheory.ae_tendsto_avg_sub_avg_integral`: the same without centring; the averages
  minus the averages of the means tend to `0`.
* `ProbabilityTheory.ae_tendsto_avg_zero_of_bounded_of_orthogonal`: pairwise orthogonal instead of
  pairwise independent variables.
* `ProbabilityTheory.ae_tendsto_avg_zero_of_bounded_of_variance_le`: the general step, from a
  bound `Var Sₙ ≤ n C²`; via `ProbabilityTheory.ae_eventually_abs_lt_of_summable_variance_div_sq`
  (Chebyshev and Borel–Cantelli) and `ProbabilityTheory.ae_eventually_abs_sum_range_sq_lt` (the
  partial sums along the squares).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace ProbabilityTheory

/-- The partial sums of a sequence bounded by `C` move by at most `2 ⌊√n⌋ C` between
`⌊√n⌋²` and `n`. -/
theorem abs_sum_range_le_abs_sum_range_sqrt_sq_add {y : ℕ → ℝ} {C : ℝ} (hC : ∀ i, |y i| ≤ C)
    (n : ℕ) :
    |∑ i ∈ range n, y i| ≤ |∑ i ∈ range (Nat.sqrt n ^ 2), y i| + 2 * Nat.sqrt n * C := by
  have hlo := Nat.sqrt_le' n
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hn : ((n - Nat.sqrt n ^ 2 : ℕ) : ℝ) ≤ 2 * Nat.sqrt n := by
    have := (Nat.cast_le (α := ℝ)).2 (Nat.sqrt_le_add n)
    rw [Nat.cast_sub hlo]
    push_cast at this ⊢
    nlinarith
  rw [← sum_range_add_sum_Ico y hlo]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  calc |∑ i ∈ Ico (Nat.sqrt n ^ 2) n, y i| ≤ ∑ i ∈ Ico (Nat.sqrt n ^ 2) n, |y i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ (n - Nat.sqrt n ^ 2 : ℕ) * C := by
        have := sum_le_card_nsmul (Ico (Nat.sqrt n ^ 2) n) (fun i ↦ |y i|) C fun i _ ↦ hC i
        rwa [Nat.card_Ico, nsmul_eq_mul] at this
    _ ≤ 2 * Nat.sqrt n * C := mul_le_mul_of_nonneg_right hn hC0

/-- If the partial sums of a bounded sequence are small along the squares, its averages tend to
`0`. -/
theorem tendsto_avg_of_tendsto_avg_sq {y : ℕ → ℝ} {C : ℝ} (hC : ∀ i, |y i| ≤ C)
    (hsq : ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
      |∑ i ∈ range ((m + 1) ^ 2), y i| ≤ ε * ((m : ℝ) + 1) ^ 2) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, y i) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hsq (δ / 4) (by positivity))
  obtain ⟨M₂, hM₂⟩ := exists_nat_ge (8 * C / δ)
  refine ⟨(max M₁ M₂ + 1) ^ 2, fun n hn ↦ ?_⟩
  have hs := Nat.le_sqrt'.mpr hn
  obtain ⟨m, hm⟩ : ∃ m, Nat.sqrt n = m + 1 := ⟨Nat.sqrt n - 1, by omega⟩
  have hlo : ((m : ℝ) + 1) ^ 2 ≤ n := by exact_mod_cast hm ▸ Nat.sqrt_le' n
  have h1 := hM₁ m (by omega)
  have h2 := abs_sum_range_le_abs_sum_range_sqrt_sq_add hC n
  have h3 : (M₂ : ℝ) ≤ m := by exact_mod_cast (show M₂ ≤ m by omega)
  rw [hm] at h2
  push_cast at h2
  rw [div_le_iff₀ hδ] at hM₂
  have h4 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ (h4.trans_le hlo)]
  nlinarith [mul_le_mul_of_nonneg_left (hM₂.trans (mul_le_mul_of_nonneg_right h3 hδ.le))
    (by positivity : (0 : ℝ) ≤ m + 1), mul_le_mul_of_nonneg_left hlo hδ.le, mul_pos hδ h4]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/- ### Chebyshev and Borel–Cantelli along the squares -/

/-- **Chebyshev and Borel–Cantelli.** Centred square-integrable random variables `Zₘ` with
`∑ₘ Var Zₘ / aₘ²` finite satisfy `|Zₘ| < aₘ` for all large `m`, almost surely. -/
theorem ae_eventually_abs_lt_of_summable_variance_div_sq {Z : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hL2 : ∀ m, MemLp (Z m) 2 μ) (hmean : ∀ m, μ[Z m] = 0) (ha : ∀ m, 0 < a m)
    (hsum : Summable fun m ↦ variance (Z m) μ / a m ^ 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, |Z m ω| < a m := by
  let A : ℕ → Set Ω := fun m ↦ {ω | a m ≤ |Z m ω - μ[Z m]|}
  have hfin : ∑' m, μ (A m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun m ↦ meas_ge_le_variance_div_sq (hL2 m) (ha m))
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with m hm
  simpa [A, hmean] using hm

/-- For square-integrable centred `Yᵢ` whose partial sums satisfy `Var Sₙ ≤ n C²`, almost surely
`|S_{(m + 1)²}| < ε (m + 1)²` for all large `m`. -/
theorem ae_eventually_abs_sum_range_sq_lt {Y : ℕ → Ω → ℝ} {C ε : ℝ}
    (hL2 : ∀ i, MemLp (Y i) 2 μ) (hmean : ∀ i, μ[Y i] = 0)
    (hvarS : ∀ n : ℕ, variance (∑ i ∈ range n, Y i) μ ≤ n * C ^ 2) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      |∑ i ∈ range ((m + 1) ^ 2), Y i ω| < ε * ((m : ℝ) + 1) ^ 2 := by
  have hSmean : ∀ n, μ[∑ i ∈ range n, Y i] = 0 := fun n ↦ by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hL2 i).integrable one_le_two]
    simp [hmean]
  have hsumm : Summable fun m : ℕ ↦ C ^ 2 / ε ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have h := ae_eventually_abs_lt_of_summable_variance_div_sq
    (Z := fun m ↦ ∑ i ∈ range ((m + 1) ^ 2), Y i) (a := fun m : ℕ ↦ ε * ((m : ℝ) + 1) ^ 2)
    (fun m ↦ memLp_finsetSum' _ fun i _ ↦ hL2 i) (fun m ↦ hSmean _) (fun m ↦ by positivity)
    (hsumm.of_nonneg_of_le (fun m ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) fun m ↦ ?_)
  · simpa only [Finset.sum_apply] using h
  have hv := hvarS ((m + 1) ^ 2)
  push_cast at hv
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ((m : ℝ) + 1) ^ 2 * C ^ 2 := hv
    _ = C ^ 2 / ε ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) * (ε * ((m : ℝ) + 1) ^ 2) ^ 2 := by
      field_simp

/- ### The strong law from a variance bound -/

/-- A strong law of large numbers for uniformly bounded, centred real random variables whose
partial sums `Sₙ` satisfy `Var Sₙ ≤ n C²`: their averages tend to `0` almost surely. -/
theorem ae_tendsto_avg_zero_of_bounded_of_variance_le {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hmeas : ∀ i, Measurable (Y i)) (hC : ∀ i ω, |Y i ω| ≤ C) (hmean : ∀ i, μ[Y i] = 0)
    (hvarS : ∀ n : ℕ, variance (∑ i ∈ range n, Y i) μ ≤ n * C ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, Y i ω) / n) atTop (𝓝 0) := by
  have hL2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦ MemLp.of_bound (hmeas i).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC i ω)
  have hBC : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      |∑ i ∈ range ((m + 1) ^ 2), Y i ω| < 1 / ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 :=
    fun k ↦ ae_eventually_abs_sum_range_sq_lt hL2 hmean hvarS (by positivity)
  filter_upwards [ae_all_iff.mpr hBC] with ω hω
  refine tendsto_avg_of_tendsto_avg_sq (C := C) (fun i ↦ hC i ω) fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with m hm
  exact hm.le.trans (by gcongr)

/-- A bounded random variable has second moment at most `C²`. -/
theorem integral_sq_le_of_abs_le {Y : Ω → ℝ} {C : ℝ} (hmeas : Measurable Y)
    (hC : ∀ ω, |Y ω| ≤ C) : μ[Y ^ 2] ≤ C ^ 2 := by
  have hL2 : MemLp Y 2 μ := MemLp.of_bound hmeas.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  calc μ[Y ^ 2] ≤ μ[fun _ ↦ C ^ 2] :=
        integral_mono (f := Y ^ 2) (g := fun _ ↦ C ^ 2) hL2.integrable_sq
          (integrable_const _) fun ω ↦ by
          simp only [Pi.pow_apply]
          rw [← sq_abs (Y ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2
    _ = C ^ 2 := by simp

/-- **Strong law of large numbers** for uniformly bounded, pairwise independent, centred real
random variables: their averages tend to `0` almost surely. -/
theorem ae_tendsto_avg_zero_of_bounded {Y : ℕ → Ω → ℝ} {C : ℝ} (hmeas : ∀ i, Measurable (Y i))
    (hind : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ) (hC : ∀ i ω, |Y i ω| ≤ C)
    (hmean : ∀ i, μ[Y i] = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, Y i ω) / n) atTop (𝓝 0) := by
  have hL2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦ MemLp.of_bound (hmeas i).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC i ω)
  refine ae_tendsto_avg_zero_of_bounded_of_variance_le hmeas hC hmean fun n ↦ ?_
  rw [IndepFun.variance_sum (fun i _ ↦ hL2 i) (fun i _ j _ hij ↦ hind hij)]
  calc ∑ i ∈ range n, variance (Y i) μ ≤ ∑ _i ∈ range n, C ^ 2 := sum_le_sum fun i _ ↦
        (variance_le_expectation_sq (hmeas i).aestronglyMeasurable).trans
          (integral_sq_le_of_abs_le (hmeas i) (hC i))
    _ = n * C ^ 2 := by simp

/-- **Strong law of large numbers** for uniformly bounded, pairwise independent real random
variables (not centred): almost surely the averages minus the averages of the means tend to `0`. -/
theorem ae_tendsto_avg_sub_avg_integral {X : ℕ → Ω → ℝ} {C : ℝ} (hmeas : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) (hC : ∀ i ω, |X i ω| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / n -
      (∑ i ∈ range n, μ[X i]) / n) atTop (𝓝 0) := by
  have hint : ∀ i, Integrable (X i) μ := fun i ↦ .of_bound (hmeas i).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC i ω))
  have hE : ∀ i, |μ[X i]| ≤ C := fun i ↦ by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all μ fun ω ↦
      (Real.norm_eq_abs _).trans_le (hC i ω))
  filter_upwards [ae_tendsto_avg_zero_of_bounded (μ := μ) (C := 2 * C)
    (Y := fun i ω ↦ X i ω - μ[X i]) (fun i ↦ (hmeas i).sub_const _)
    (fun i j hij ↦ (hind hij).comp (measurable_id.sub_const _) (measurable_id.sub_const _))
    (fun i ω ↦ (abs_sub _ _).trans (by linarith [hC i ω, hE i]))
    (fun i ↦ by simp [integral_sub (hint i) (integrable_const _)])] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [Finset.sum_sub_distrib, sub_div]

/-- **Strong law of large numbers** for uniformly bounded, centred, pairwise orthogonal
(`𝔼[Yᵢ Yⱼ] = 0` for `i ≠ j`) real random variables, e.g. bounded martingale differences: their
averages tend to `0` almost surely. -/
theorem ae_tendsto_avg_zero_of_bounded_of_orthogonal {Y : ℕ → Ω → ℝ} {C : ℝ}
    (hmeas : ∀ i, Measurable (Y i)) (horth : Pairwise fun i j ↦ μ[Y i * Y j] = 0)
    (hC : ∀ i ω, |Y i ω| ≤ C) (hmean : ∀ i, μ[Y i] = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, Y i ω) / n) atTop (𝓝 0) := by
  have hL2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦ MemLp.of_bound (hmeas i).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC i ω)
  refine ae_tendsto_avg_zero_of_bounded_of_variance_le hmeas hC hmean fun n ↦ ?_
  have hSm : AEStronglyMeasurable (∑ i ∈ range n, Y i) μ :=
    by simpa only [← Finset.sum_fn] using
      (Finset.measurable_sum (range n) fun i _ ↦ hmeas i).aestronglyMeasurable
  refine (variance_le_expectation_sq hSm).trans ?_
  have hint : ∀ i j, Integrable (Y i * Y j) μ := fun i j ↦ (hL2 i).integrable_mul (hL2 j)
  have hexp : (∑ i ∈ range n, Y i) ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, Y i * Y j := by
    rw [sq, Finset.sum_mul_sum]
  calc μ[(∑ i ∈ range n, Y i) ^ 2] = ∑ i ∈ range n, ∑ j ∈ range n, μ[Y i * Y j] := by
        rw [hexp]
        simp only [Finset.sum_apply]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint i j]
    _ = ∑ i ∈ range n, μ[Y i ^ 2] := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ horth (Ne.symm hji)) (fun h ↦ (h hi).elim), sq]
    _ ≤ ∑ _i ∈ range n, C ^ 2 := sum_le_sum fun i _ ↦ integral_sq_le_of_abs_le (hmeas i) (hC i)
    _ = n * C ^ 2 := by simp

end ProbabilityTheory
