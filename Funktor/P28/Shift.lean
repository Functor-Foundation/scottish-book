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
import Funktor.P28.SlowBlocks
import FormalConjecturesForMathlib.Analysis.SpecificLimits.Blocks
import Funktor.P28.Rotate

/-!
# Shifting the `C₁`-sum by moving one positive term per block

Let `∑ x n` be `C₁`-summable with sum `σ` and let `(q j, q (j + 1)]` be blocks with
`x (q (j + 1)) > 0`. Moving, in every block, the last term `x (q (j + 1))` back to the place
`P j ∈ (q j, q (j + 1)]` changes the partial sums only for `P j ≤ M < q (j + 1)`, by
`x (q (j + 1)) - x M`. Over the block this adds `u j · x (q (j + 1))` (`u j = q (j + 1) - P j`)
to the sum of the partial sums, up to two partial sums. If
`u j · x (q (j + 1)) ≈ D · (q (j + 1) - q j)` and the blocks grow slowly (`exists_slow_blocks`), the `C₁`-sum becomes `σ + D`
(`tendsto_cesaroMean_rot`). For `0 < D < δ ≤ x (q (j + 1))` the choice
`u j = ⌊D (q (j + 1) - q j) / x (q (j + 1))⌋` works (`exists_shift_step` in `Funktor.P28.Dense`).
-/

open Finset Filter Topology

namespace Funktor.P28

variable {x : ℕ → ℝ} {σ : ℝ}

/-- `|∑_{n<i} x n| + |∑_{n≤i} x n|`: a bound for the partial sum `∑_{n<i} x n` and the
term `x i`. -/
noncomputable def psBound (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  |∑ n ∈ range i, x n| + |∑ n ∈ range (i + 1), x n|

lemma psBound_nonneg (i : ℕ) : 0 ≤ psBound x i := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma abs_le_psBound (i : ℕ) : |x i| ≤ psBound x i := by
  unfold psBound
  rw [sum_range_succ]
  calc |x i| = |(∑ n ∈ range i, x n + x i) - ∑ n ∈ range i, x n| := by ring_nf
    _ ≤ |∑ n ∈ range i, x n + x i| + |∑ n ∈ range i, x n| := abs_sub _ _
    _ = _ := add_comm _ _

lemma abs_sum_le_psBound (i : ℕ) : |∑ n ∈ range i, x n| ≤ psBound x i :=
  le_add_of_nonneg_right (abs_nonneg _)

/-- For a `C₁`-summable series, `psBound x k = o(k)`. -/
theorem tendsto_psBound_div (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) :
    Tendsto (fun k : ℕ ↦ psBound x k / k) atTop (𝓝 0) := by
  have h1 := tendsto_partialSum_div h
  have h1' : Tendsto (fun N : ℕ ↦ |∑ n ∈ range (N + 1), x n| / N) atTop (𝓝 0) := by
    have := h1.abs
    rw [abs_zero] at this
    refine this.congr fun N ↦ ?_
    rw [abs_div, Nat.abs_cast]
  have h2 : Tendsto (fun N : ℕ ↦ |∑ n ∈ range N, x n| / N) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_
      (h1'.comp (tendsto_sub_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_apply]
    rw [show N - 1 + 1 = N by omega]
    have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    exact div_le_div_of_nonneg_left (abs_nonneg _) hN1 hle
  have := h2.add h1'
  rw [add_zero] at this
  refine this.congr fun N ↦ ?_
  simp only [psBound, add_div]

lemma abs_sum_Ico_le (x : ℕ → ℝ) (a b : ℕ) :
    |∑ n ∈ Ico a b, x n| ≤ |∑ n ∈ range b, x n| + |∑ n ∈ range a, x n| := by
  rcases le_total a b with h | h
  · rw [sum_Ico_eq_sub _ h]
    exact abs_sub _ _
  · rw [Ico_eq_empty_of_le h, sum_empty, abs_zero]
    positivity

section Blocks

variable {q P : ℕ → ℕ} (hq : StrictMono q) (hP1 : ∀ j, q j < P j) (hP2 : ∀ j, P j ≤ q (j + 1))
include hq hP1 hP2

omit hq hP2 in
lemma rot_hQP (j : ℕ) : (fun j ↦ q (j + 1)) j < P (j + 1) := hP1 (j + 1)

/-- Inside the block `[q j, q (j + 1))` the partial sums change only from `P j` on. -/
lemma partialSum_rot_block {j M : ℕ} (h1 : q j ≤ M) (h2 : M < q (j + 1)) :
    ∑ n ∈ range (M + 1), x (rotFun P (fun j ↦ q (j + 1)) n)
      = ∑ n ∈ range (M + 1), x n + (if P j ≤ M then x (q (j + 1)) - x M else 0) := by
  split_ifs with hPM
  · exact sum_range_rotFun_of_mem hP2 (rot_hQP hP1) x hPM h2
  · rw [add_zero]
    refine sum_range_rotFun_of_not_mem hP2 (rot_hQP hP1) x fun i ⟨hi1, hi2⟩ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · have := hq.monotone (show i + 1 ≤ j by omega)
      omega
    · exact hPM hi1
    · have h3 := hP1 i
      have h4 := hq.monotone (show j + 1 ≤ i by omega)
      omega

/-- The change of the sum of partial sums over `[q j, N)`. -/
lemma sum_Ico_partialSum_rot {j N : ℕ} (h2 : N ≤ q (j + 1)) :
    ∑ M ∈ Ico (q j) N, (∑ n ∈ range (M + 1), x (rotFun P (fun j ↦ q (j + 1)) n)
      - ∑ n ∈ range (M + 1), x n)
      = ((N - P j : ℕ) : ℝ) * x (q (j + 1)) - ∑ M ∈ Ico (P j) N, x M := by
  have e1 : ∀ M ∈ Ico (q j) N, (∑ n ∈ range (M + 1), x (rotFun P (fun j ↦ q (j + 1)) n)
      - ∑ n ∈ range (M + 1), x n) = if P j ≤ M then x (q (j + 1)) - x M else 0 := by
    intro M hM
    obtain ⟨hM1, hM2⟩ := mem_Ico.1 hM
    rw [partialSum_rot_block hq hP1 hP2 hM1 (by omega)]
    ring
  rw [sum_congr rfl e1, sum_ite, sum_const_zero, add_zero]
  have hfil : (Ico (q j) N).filter (fun M ↦ P j ≤ M) = Ico (P j) N := by
    ext M
    simp only [mem_filter, mem_Ico]
    have := hP1 j
    omega
  rw [hfil, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]

end Blocks

/-- **The shift.** Moving, in every block `(q j, q (j + 1)]`, the last term back by
`q (j + 1) - P j` places, with `(q (j + 1) - P j) · x (q (j + 1)) ≈ D · (q (j + 1) - q j)`, adds `D`
to the `C₁`-sum, provided the blocks grow slowly. -/
theorem tendsto_cesaroMean_rot (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) {q P : ℕ → ℕ}
    (hq : StrictMono q) (hP1 : ∀ j, q j < P j) (hP2 : ∀ j, P j ≤ q (j + 1)) {D : ℝ}
    (hD : 0 < D) (hqx : ∀ j, 0 < x (q (j + 1)))
    (hu1 : ∀ j, ((q (j + 1) - P j : ℕ) : ℝ) * x (q (j + 1)) ≤ D * ((q (j + 1) : ℝ) - q j))
    (hu2 : ∀ j, D * ((q (j + 1) : ℝ) - q j) < ((q (j + 1) - P j : ℕ) : ℝ) * x (q (j + 1))
      + x (q (j + 1)))
    (hA : ∀ ε > 0, ∀ᶠ j in atTop,
      partialSups (psBound x) (q (j + 1)) ≤ ε * ((q (j + 1) : ℝ) - q j))
    (hB : ∀ ε > 0, ∀ᶠ j in atTop, ((q (j + 1) : ℝ) - q j) ≤ ε * q j) :
    Tendsto (cesaroMean (x ∘ rotPerm hP2 (rot_hQP hP1))) atTop (𝓝 (σ + D)) := by
  set Φ := partialSups (psBound x) with hΦ
  set e : ℕ → ℝ := fun M ↦ ∑ n ∈ range (M + 1), x (rotFun P (fun j ↦ q (j + 1)) n)
      - ∑ n ∈ range (M + 1), x n with he
  set F : ℕ → ℝ := fun N ↦ ∑ M ∈ range N, e M - D * N with hF
  -- bounds by `Φ` inside the block
  have hΦx : ∀ j, x (q (j + 1)) ≤ Φ (q (j + 1)) := fun j ↦
    (le_abs_self _).trans ((abs_le_psBound _).trans (le_partialSups_of_le _ le_rfl))
  have hΦs : ∀ j a b, a ≤ q (j + 1) → b ≤ q (j + 1) →
      |∑ n ∈ Ico a b, x n| ≤ 2 * Φ (q (j + 1)) := by
    intro j a b ha hb
    have h1 := (abs_sum_le_psBound (x := x) b).trans (le_partialSups_of_le _ hb)
    have h2 := (abs_sum_le_psBound (x := x) a).trans (le_partialSups_of_le _ ha)
    linarith [abs_sum_Ico_le x a b]
  -- increments of `F`
  have hFdiff : ∀ j N, q j ≤ N → N ≤ q (j + 1) →
      F N - F (q j) = ((N - P j : ℕ) : ℝ) * x (q (j + 1)) - ∑ M ∈ Ico (P j) N, x M
        - D * ((N : ℝ) - q j) := by
    intro j N h1 h2
    simp only [hF]
    rw [← sum_Ico_partialSum_rot hq hP1 hP2 h2, ← sum_range_add_sum_Ico _ h1]
    simp only [he]
    ring
  have hcard : ∀ j N, N ≤ q (j + 1) → ((N - P j : ℕ) : ℝ) ≤ ((q (j + 1) - P j : ℕ) : ℝ) :=
    fun j N hN ↦ by exact_mod_cast Nat.sub_le_sub_right hN _
  have hFlim : Tendsto (fun N : ℕ ↦ F N / N) atTop (𝓝 0) := by
    refine tendsto_div_natCast_of_blocks hq (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
    · filter_upwards [hA (ε / 3) (by positivity)] with j hj
      have hj1 := hq (Nat.lt_succ_self j)
      rw [hFdiff j _ hj1.le le_rfl]
      have hs := hΦs j (P j) (q (j + 1)) (hP2 j) le_rfl
      have hu1j := hu1 j
      have hu2j := hu2 j
      have hxj := hΦx j
      rw [abs_le] at hs ⊢
      constructor <;> linarith
    · filter_upwards [hA 1 one_pos, hB (ε / (2 * D + 2)) (by positivity)] with j hA1 hBj N hN1 hN2
      rw [hFdiff j N hN1.le hN2]
      have hs := hΦs j (P j) N (hP2 j) hN2
      have hc := hcard j N hN2
      have hu1j := hu1 j
      have hx0 := hqx j
      have hcv : ((N - P j : ℕ) : ℝ) * x (q (j + 1)) ≤ D * ((q (j + 1) : ℝ) - q j) :=
        (mul_le_mul_of_nonneg_right hc hx0.le).trans hu1j
      have hcv0 : 0 ≤ ((N - P j : ℕ) : ℝ) * x (q (j + 1)) := by positivity
      have hNq : (N : ℝ) ≤ q (j + 1) := by exact_mod_cast hN2
      have hqN : (q j : ℝ) ≤ N := by exact_mod_cast hN1.le
      have hBj' : (2 * D + 2) * ((q (j + 1) : ℝ) - q j) ≤ ε * q j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hBj
        linarith
      rw [abs_le] at hs ⊢
      constructor <;> nlinarith
  -- the Cesàro means
  have hmean : ∀ N : ℕ, 1 ≤ N → cesaroMean (x ∘ rotPerm hP2 (rot_hQP hP1)) N
      = cesaroMean x N + D + F N / N := by
    intro N hN
    have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have h1 := sum_range_partialSum_eq (x ∘ rotPerm hP2 (rot_hQP hP1)) N
    have h2 := sum_range_partialSum_eq x N
    have h3 : ∑ M ∈ range N, ∑ n ∈ range (M + 1), (x ∘ rotPerm hP2 (rot_hQP hP1)) n
        = ∑ M ∈ range N, ∑ n ∈ range (M + 1), x n + ∑ M ∈ range N, e M := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun M _ ↦ ?_
      simp only [he, Function.comp_apply, rotPerm_apply]
      ring
    have h4 : F N = ∑ M ∈ range N, e M - D * N := rfl
    field_simp
    linarith
  have := (h.add_const D).add hFlim
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hmean N hN]

end Funktor.P28
