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
import FormalConjectures.ScottishBook.«88»
import FormalConjecturesForMathlib.Analysis.Fourier.RudinShapiro
import FormalConjecturesForMathlib.Analysis.Fourier.DiscreteHankel

/-!
# Scottish Book Problem 88: proof (negative answer, an explicit sequence)

The sequence `a` consists of disjoint blocks: on `[4^j, 2·4^j)` it equals `16^(-j)` times the
coefficients `±1` of the Rudin–Shapiro polynomial `P_{2j}` (degree `< 4^j`), and `0` elsewhere.

* Each block contributes `∑_{k ∈ block} (k+1)|a_k| ≥ 4^j · 4^j · 16^(-j) = 1`, so
  `∑ (n+1)|a_n|` diverges.
* For `|x_n| ≤ C`, the Mazur sum of block `j` (for all finite truncations) satisfies
  `∑_m |∑_n a^{(j)}_{m+n} x_n| ≤ 16^(-j) · √(2·4^j) · 2·4^j · C = 2√2 C 2^(-j)` (`IsPrimitiveRoot.abs_hankel_le`: discrete Fourier
  transform of length `4·4^j`, the Rudin–Shapiro bound `‖P_{2j}‖ ≤ √(2·4^j)` on the circle and
  Cauchy–Schwarz), so Mazur's series is at most `4√2 C` and converges.

Written independently. Published negative answers: Kwapień–Pełczyński (Studia Math. 34 (1970),
credited in Kwapień's 2nd-edition commentary), Eggermont–Leung (Proc. Amer. Math. Soc. 96 (1986))
and Peller (Studia Math. 180 (2007), from his 1982 results on Hankel matrices). We did not
formalize those arguments. Testing a Hankel form against flat (Rudin–Shapiro) polynomials on
dyadic blocks is a standard device; we did not search the literature for this exact sequence and
make no claim of novelty.

Banach's matrix remark (`scottish_book_88.variants.banach_remark`) follows with the Hankel matrix
`A m n = a (m + n)`: `Σₘ Σₙ |a (m + n)| = Σₖ (k + 1) |a k|` (`banach_remark_of`).
-/

namespace Funktor.ScottishBook88

open Finset Filter Topology RudinShapiro

/-- Block `j`: `16^(-j)` times the Rudin–Shapiro coefficients of `P_{2j}` on `[4^j, 2·4^j)`. -/
noncomputable def blk (j k : ℕ) : ℝ :=
  if 4 ^ j ≤ k ∧ k < 2 * 4 ^ j then (1 / 16 : ℝ) ^ j * (coeffs (2 * j)).1 (k - 4 ^ j) else 0

/-- The counterexample: the sum of the (disjoint) blocks. -/
noncomputable def a (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), blk j k

lemma blk_eq_zero_of_lt {j k : ℕ} (h : k < 4 ^ j) : blk j k = 0 := by
  simp [blk]; omega

lemma blk_eq_zero_of_ge {j k : ℕ} (h : 2 * 4 ^ j ≤ k) : blk j k = 0 := by
  simp [blk]; omega

lemma mem_of_blk_ne_zero {j k : ℕ} (h : blk j k ≠ 0) : 4 ^ j ≤ k ∧ k < 2 * 4 ^ j := by
  by_contra h'; simp [blk, h'] at h

lemma eq_of_mem_mem {i j k : ℕ} (hi : 4 ^ i ≤ k ∧ k < 2 * 4 ^ i)
    (hj : 4 ^ j ≤ k ∧ k < 2 * 4 ^ j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega
  · have : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this; omega

lemma a_eq_sum {k J : ℕ} (hJ : k < J) : a k = ∑ j ∈ range J, blk j k := by
  unfold a
  refine sum_subset (range_subset_range.2 (by omega)) fun j hj hj' ↦ blk_eq_zero_of_lt ?_
  have : k < j := by simp at hj hj'; omega
  exact this.trans (Nat.lt_pow_self (by norm_num))

lemma a_eq_blk {j k : ℕ} (hk : 4 ^ j ≤ k ∧ k < 2 * 4 ^ j) : a k = blk j k := by
  unfold a
  have hj : j < k + 1 := by have := Nat.lt_pow_self (n := j) (a := 4) (by norm_num); omega
  rw [sum_eq_single j (fun i _ hi ↦ by
      by_contra h; exact hi (eq_of_mem_mem (mem_of_blk_ne_zero h) hk))
    (fun h ↦ absurd (mem_range.2 hj) h)]

lemma abs_a_of_mem {j k : ℕ} (hk : 4 ^ j ≤ k ∧ k < 2 * 4 ^ j) : |a k| = (1 / 16 : ℝ) ^ j := by
  rw [a_eq_blk hk, blk, if_pos hk, abs_mul, (abs_coeffs _ _).1, mul_one, abs_of_nonneg (by positivity)]

lemma abs_a_le (k : ℕ) : |a k| ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
  by_cases h : a k = 0
  · rw [h, abs_zero]; positivity
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
  have hk := mem_of_blk_ne_zero hj
  rw [abs_a_of_mem hk, le_div_iff₀ (by positivity)]
  have h2 : ((k : ℝ) + 1) ^ 2 ≤ 4 * 16 ^ j := by
    have : (k : ℝ) + 1 ≤ 2 * 4 ^ j := by exact_mod_cast hk.2
    calc ((k : ℝ) + 1) ^ 2 ≤ (2 * 4 ^ j) ^ 2 := by gcongr
      _ = 4 * 16 ^ j := by rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  calc (1 / 16 : ℝ) ^ j * ((k : ℝ) + 1) ^ 2 ≤ (1 / 16) ^ j * (4 * 16 ^ j) := by gcongr
    _ = 4 := by rw [mul_left_comm, ← mul_pow]; norm_num

lemma summable_abs_a : Summable fun k ↦ |a k| := by
  have hs : Summable fun k : ℕ ↦ 4 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa [div_eq_mul_inv] using this.mul_left 4
  exact hs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) abs_a_le

/- ### The Fourier polynomial of a block -/

lemma sum_blk_pow (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∑ s ∈ range (4 * 4 ^ j), (blk j s : ℂ) * z ^ (4 * 4 ^ j - s) =
      ((1 / 16 : ℝ) ^ j : ℂ) * z ^ (3 * 4 ^ j) * polyP (2 * j) z⁻¹ := by
  set N := 4 ^ j with hN
  have hL : 4 * N = N + (N + 2 * N) := by ring
  rw [hL, sum_range_add, sum_range_add]
  have h1 : ∑ s ∈ range N, (blk j s : ℂ) * z ^ (N + (N + 2 * N) - s) = 0 :=
    sum_eq_zero fun s hs ↦ by rw [blk_eq_zero_of_lt (mem_range.1 hs)]; simp
  have h3 : ∑ k ∈ range (2 * N), (blk j (N + (N + k)) : ℂ) * z ^ (N + (N + 2 * N) - (N + (N + k)))
      = 0 := sum_eq_zero fun k _ ↦ by rw [blk_eq_zero_of_ge (by omega)]; simp
  rw [h1, h3, zero_add, add_zero, polyP, mul_sum]
  have hP : 2 ^ (2 * j) = N := by rw [pow_mul, hN]; norm_num
  rw [hP]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have hb : blk j (N + k) = (1 / 16 : ℝ) ^ j * (coeffs (2 * j)).1 k := by
    rw [blk, if_pos (by omega), Nat.add_sub_cancel_left]
  have he : N + (N + 2 * N) - (N + k) = 3 * N - k := by omega
  rw [hb, he, pow_sub₀ _ hz (by omega), inv_pow]
  push_cast
  ring

lemma norm_sum_blk_le (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ s ∈ range (4 * 4 ^ j), (blk j s : ℂ) * z ^ (4 * 4 ^ j - s)‖ ≤
      (1 / 16 : ℝ) ^ j * √(2 ^ (2 * j + 1)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h16 : ‖((1 / 16 : ℝ) : ℂ)‖ = 1 / 16 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  rw [sum_blk_pow j hz0, norm_mul, norm_mul, norm_pow, norm_pow, h16, hz, one_pow, mul_one]
  gcongr
  exact norm_polyP_le _ (by rw [norm_inv, hz, inv_one])

/- ### Mazur's sums for one block -/

lemma sqrt_two_pow (j : ℕ) : √(2 ^ (2 * j + 1) : ℝ) = √2 * 2 ^ j := by
  rw [pow_succ, pow_mul, mul_comm, Real.sqrt_mul (by norm_num), show ((2 : ℝ) ^ 2) ^ j = (2 ^ j) ^ 2
    by rw [← pow_mul, ← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]

lemma block_bound (j M R : ℕ) (x : ℕ → ℝ) {C : ℝ} (hx : ∀ n, |x n| ≤ C) :
    ∑ m ∈ range M, |∑ n ∈ range R, blk j (m + n) * x n| ≤ 2 * √2 * C * (1 / 2) ^ j := by
  set N := 4 ^ j with hN
  set W := 2 * N
  set L := 4 * N
  have hC : 0 ≤ C := (abs_nonneg _).trans (hx 0)
  set x' : ℕ → ℝ := fun n ↦ if n < R then x n else 0
  set Y : ℕ → ℝ := fun m ↦ ∑ n ∈ range W, blk j (m + n) * x' n
  have h1 : ∀ m, ∑ n ∈ range R, blk j (m + n) * x n = Y m := by
    intro m
    have e1 : ∑ n ∈ range R, blk j (m + n) * x n = ∑ n ∈ range (max R W), blk j (m + n) * x' n := by
      rw [show ∑ n ∈ range R, blk j (m + n) * x n = ∑ n ∈ range R, blk j (m + n) * x' n from
        sum_congr rfl fun n hn ↦ by simp [x', mem_range.1 hn]]
      exact sum_subset (range_subset_range.2 (le_max_left _ _))
        fun n _ hn ↦ by simp [x', show ¬ n < R by simpa using hn]
    have e2 : Y m = ∑ n ∈ range (max R W), blk j (m + n) * x' n :=
      sum_subset (range_subset_range.2 (le_max_right _ _)) fun n _ hn ↦ by
        rw [blk_eq_zero_of_ge (by simp at hn; omega), zero_mul]
    rw [e1, e2]
  have hY0 : ∀ m, W ≤ m → Y m = 0 := fun m hm ↦
    sum_eq_zero fun n _ ↦ by rw [blk_eq_zero_of_ge (by omega), zero_mul]
  have h2 : ∑ m ∈ range M, |Y m| ≤ ∑ m ∈ range W, |Y m| := by
    calc ∑ m ∈ range M, |Y m| ≤ ∑ m ∈ range (max M W), |Y m| :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
            fun _ _ _ ↦ abs_nonneg _
      _ = ∑ m ∈ range W, |Y m| := (sum_subset (range_subset_range.2 (le_max_right _ _))
            fun m _ hm ↦ by rw [hY0 m (by simpa using hm), abs_zero]).symm
  set u : ℕ → ℝ := fun m ↦ if 0 ≤ Y m then 1 else -1
  have h3 : ∑ m ∈ range W, |Y m| = ∑ m ∈ range W, ∑ n ∈ range W, blk j (m + n) * u m * x' n := by
    refine sum_congr rfl fun m _ ↦ ?_
    have : |Y m| = u m * Y m := by
      by_cases h : 0 ≤ Y m
      · simp [u, h, abs_of_nonneg h]
      · simp [u, h, abs_of_neg (not_le.1 h)]
    rw [this, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  have hL0 : L ≠ 0 := by positivity
  have hω := Complex.isPrimitiveRoot_exp L hL0
  set ω := Complex.exp (2 * Real.pi * Complex.I / L)
  have hB : ∀ t ∈ range L, ‖∑ s ∈ range L, (blk j s : ℂ) * ω ^ (t * (L - s))‖ ≤
      (1 / 16 : ℝ) ^ j * √(2 ^ (2 * j + 1)) := by
    intro t _
    simp_rw [pow_mul]
    exact norm_sum_blk_le j (by rw [norm_pow, hω.norm'_eq_one hL0, one_pow])
  have h4 := IsPrimitiveRoot.abs_hankel_le hω hL0 (M := W) (by omega) (blk j) u x' hB
  have hu : ∑ m ∈ range W, u m ^ 2 = W := by
    rw [sum_congr rfl fun m _ ↦ show u m ^ 2 = 1 by by_cases h : 0 ≤ Y m <;> simp [u, h]]
    simp
  have hx' : ∑ n ∈ range W, x' n ^ 2 ≤ W * C ^ 2 := by
    calc ∑ n ∈ range W, x' n ^ 2 ≤ ∑ n ∈ range W, C ^ 2 := sum_le_sum fun n _ ↦ by
          have : |x' n| ≤ C := by by_cases h : n < R <;> simp [x', h, hx, hC]
          exact sq_le_sq' (by linarith [neg_abs_le (x' n)]) (le_trans (le_abs_self _) this)
      _ = W * C ^ 2 := by simp
  have hsx : √(∑ n ∈ range W, x' n ^ 2) ≤ √(W : ℝ) * C := by
    calc √(∑ n ∈ range W, x' n ^ 2) ≤ √(W * C ^ 2) := Real.sqrt_le_sqrt hx'
      _ = √(W : ℝ) * C := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC]
  rw [sum_congr rfl fun m _ ↦ by rw [h1 m]]
  refine h2.trans ?_
  rw [h3]
  refine (le_abs_self _).trans (h4.trans ?_)
  rw [hu]
  calc (1 / 16 : ℝ) ^ j * √(2 ^ (2 * j + 1)) * √(W : ℝ) * √(∑ n ∈ range W, x' n ^ 2)
      ≤ (1 / 16 : ℝ) ^ j * √(2 ^ (2 * j + 1)) * √(W : ℝ) * (√(W : ℝ) * C) := by gcongr
    _ = (1 / 16 : ℝ) ^ j * √(2 ^ (2 * j + 1)) * W * C := by
        have hW := Real.mul_self_sqrt (show (0 : ℝ) ≤ W by positivity)
        linear_combination ((1 / 16 : ℝ) ^ j * √(2 ^ (2 * j + 1)) * C) * hW
    _ = 2 * √2 * C * (1 / 2) ^ j := by
        rw [sqrt_two_pow]
        have : (1 / 16 : ℝ) ^ j * 2 ^ j * (4 : ℝ) ^ j = (1 / 2) ^ j := by
          rw [← mul_pow, ← mul_pow]; norm_num
        simp only [W, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linear_combination (2 * √2 * C) * this

/- ### Mazur's condition for `a` -/

lemma partial_bound (M R : ℕ) (x : ℕ → ℝ) {C : ℝ} (hx : ∀ n, |x n| ≤ C) :
    ∑ m ∈ range M, |∑ n ∈ range R, a (m + n) * x n| ≤ 4 * √2 * C := by
  set J := M + R
  have hC : 0 ≤ C := (abs_nonneg _).trans (hx 0)
  have e : ∀ m ∈ range M, ∑ n ∈ range R, a (m + n) * x n =
      ∑ j ∈ range J, ∑ n ∈ range R, blk j (m + n) * x n := by
    intro m hm
    rw [sum_comm]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [a_eq_sum (J := J) (by simp at hm hn; omega), sum_mul]
  calc ∑ m ∈ range M, |∑ n ∈ range R, a (m + n) * x n|
      ≤ ∑ m ∈ range M, ∑ j ∈ range J, |∑ n ∈ range R, blk j (m + n) * x n| :=
        sum_le_sum fun m hm ↦ by rw [e m hm]; exact abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range J, ∑ m ∈ range M, |∑ n ∈ range R, blk j (m + n) * x n| := sum_comm
    _ ≤ ∑ j ∈ range J, 2 * √2 * C * (1 / 2) ^ j := sum_le_sum fun j _ ↦ block_bound j M R x hx
    _ = 2 * √2 * C * ∑ j ∈ range J, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ 2 * √2 * C * 2 := by gcongr; exact sum_geometric_two_le J
    _ = 4 * √2 * C := by ring

theorem mazurCondition_a : ScottishBook88.MazurCondition a := by
  rintro x ⟨C, hx⟩
  have hs : ∀ m, Summable fun n ↦ a (m + n) * x n := by
    intro m
    have hsm : Summable fun n ↦ |a (n + m)| := (summable_nat_add_iff (f := fun k ↦ |a k|) m).2 summable_abs_a
    refine Summable.of_norm_bounded (hsm.mul_right C) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Nat.add_comm m n]
    exact mul_le_mul_of_nonneg_left (hx n) (abs_nonneg _)
  refine ⟨hs, summable_of_sum_range_le (c := 4 * √2 * C) (fun _ ↦ abs_nonneg _) fun M ↦ ?_⟩
  have ht : Tendsto (fun R ↦ ∑ m ∈ range M, |∑ n ∈ range R, a (m + n) * x n|) atTop
      (𝓝 (∑ m ∈ range M, |∑' n, a (m + n) * x n|)) :=
    tendsto_finsetSum _ fun m _ ↦
      (continuous_abs.tendsto _).comp (hs m).hasSum.tendsto_sum_nat
  exact le_of_tendsto' ht fun R ↦ partial_bound M R x hx

/- ### Divergence of `∑ (n+1)|a_n|` -/

lemma one_le_block_sum (j : ℕ) :
    1 ≤ ∑ k ∈ range (4 ^ j), ((((k + 4 ^ j : ℕ) : ℝ) + 1) * |a (k + 4 ^ j)|) := by
  have h : ∀ k ∈ range (4 ^ j), (1 / 4 : ℝ) ^ j ≤ (((k + 4 ^ j : ℕ) : ℝ) + 1) * |a (k + 4 ^ j)| := by
    intro k hk
    rw [abs_a_of_mem (j := j) (by simp at hk; omega)]
    have : (4 : ℝ) ^ j ≤ ((k + 4 ^ j : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (1 / 4 : ℝ) ^ j = (4 : ℝ) ^ j * (1 / 16) ^ j := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  have := card_nsmul_le_sum _ _ _ h
  rw [card_range, nsmul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  push_cast
  rw [← mul_pow]; norm_num

theorem not_summable : ¬ Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |a n| := by
  intro hs
  set f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * |a n|
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by positivity
  have ht : Tendsto (fun i ↦ ∑' k, f (k + i)) atTop (𝓝 0) := tendsto_sum_nat_add f
  have ht' : Tendsto (fun j : ℕ ↦ ∑' k, f (k + 4 ^ j)) atTop (𝓝 0) :=
    ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hge : ∀ j : ℕ, 1 ≤ ∑' k, f (k + 4 ^ j) := fun j ↦
    (one_le_block_sum j).trans (((summable_nat_add_iff (f := f) (4 ^ j)).2 hs).sum_le_tsum _
      fun k _ ↦ hf0 _)
  have := ge_of_tendsto' ht' hge
  norm_num at this

/-- **Scottish Book Problem 88 (Mazur): negative answer.** -/
theorem scottish_book_88 : type_of% _root_.ScottishBook88.scottish_book_88 :=
  fun h ↦ not_summable (h a mazurCondition_a)

/-- A sequence `a` with Mazur's condition gives Banach's matrix `A m n = a (m + n)`, and the row
sums `Σₘ Σₙ |a (m + n)|` equal `Σₖ (k + 1) |a k|`; so a negative answer to Problem 88 gives
Banach's remark. -/
theorem banach_remark_of (h : type_of% _root_.ScottishBook88.scottish_book_88) :
    type_of% _root_.ScottishBook88.scottish_book_88.variants.banach_remark := by
  push Not at h
  obtain ⟨a, ha, hdiv⟩ := h
  refine ⟨fun m n ↦ a (m + n), ha, fun hs ↦ hdiv ?_⟩
  -- `a ∈ ℓ¹`: test with `x = sign a`.
  have hl1 : Summable fun n ↦ |a n| := by
    have := (ha (fun n ↦ if 0 ≤ a n then 1 else -1) ⟨1, fun n ↦ by split_ifs <;> simp⟩).1 0
    refine this.congr fun n ↦ ?_
    simp only [zero_add]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
  have hrow : ∀ m, Summable fun n ↦ |a (m + n)| := fun m ↦ by
    have := (summable_nat_add_iff (f := fun k ↦ |a k|) m).2 hl1
    simpa [add_comm] using this
  have hprod : Summable fun p : ℕ × ℕ ↦ |a (p.1 + p.2)| :=
    (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).2 ⟨hrow, hs⟩
  have hsig : Summable fun p : (Σ k : ℕ, antidiagonal k) ↦ |a (p.2.1.1 + p.2.1.2)| :=
    (Equiv.summable_iff Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).2 hprod
  have hk := ((summable_sigma_of_nonneg (fun _ ↦ abs_nonneg _)).1 hsig).2
  refine hk.congr fun k ↦ ?_
  rw [Finset.tsum_subtype (antidiagonal k) (fun p : ℕ × ℕ ↦ |a (p.1 + p.2)|)]
  rw [sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal.1 hp]]
  simp [Finset.Nat.card_antidiagonal]

/-- **Scottish Book Problem 88, Banach's remark** on matrices (from the negative answer). -/
theorem banach_remark :
    type_of% _root_.ScottishBook88.scottish_book_88.variants.banach_remark :=
  banach_remark_of scottish_book_88

end Funktor.ScottishBook88
