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
import FormalConjecturesForMathlib.LinearAlgebra.Matrix.WalshLeading
import FormalConjecturesForMathlib.MeasureTheory.Integral.IntervalIntegral.DyadicCells
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A Walsh-type orthonormal system on `[0, b)`

For `b > 0` the functions `walsh b n` (`n : ℕ`) take the values `±1` on `[0, b)`. The function
`walsh b 0` is the constant `1`; for `n = 2 ^ k + r` with `r < 2 ^ k` the function `walsh b n` is
`Nat.walshSign r j` on the dyadic cell `j` of level `k`, times `+1` on the left half of the cell
and `-1` on its right half. These are the Walsh functions in a block ordering.

* `ScottishBook86Walsh.integral_walsh_mul_walsh`: `∫₀ᵇ walsh b m * walsh b n = b δₘₙ`.
* `ScottishBook86Walsh.integral_cell_eq_zero`: a function orthogonal on `[0, b]` to all
  `walsh b n` has zero integral over every dyadic cell of `[0, b]`.
* By `intervalIntegral.ae_eq_zero_of_integral_dyadic_eq_zero` (library) such a function vanishes
  almost everywhere on `(0, b)`; so the system is complete in `L²[0, b)`.

The proof only uses the orthogonality of the rows of the Walsh–Sylvester matrix
(`Nat.sum_walshSign_mul`) and integrals of step functions over dyadic cells.
-/

open Finset

namespace ScottishBook86Walsh

/-- Sum over `range (m * N)` of a function of `i / m`. -/
theorem sum_range_mul_div {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m N : ℕ) (hm : 0 < m) :
    ∑ i ∈ range (m * N), f (i / m) = m • ∑ j ∈ range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, smul_add]
    congr 1
    have : ∀ x ∈ range m, f ((m * N + x) / m) = f N := by
      intro x hx
      rw [mem_range] at hx
      congr 1
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hx, zero_add]
    rw [sum_congr rfl this, sum_const, card_range]

/-- Sum over `range (2 * N)` split into consecutive pairs. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    abel

/-- The discrete Walsh-type function of level `k` and row `r`, as a function of the index of a
dyadic cell of level `k + 1`: the sign `walshSign r j` on the cell `j` of level `k`, times `+1` on
its left half and `-1` on its right half. -/
def wd (r i : ℕ) : ℤ := Nat.walshSign r (i / 2) * (-1) ^ (i % 2)

theorem wd_two_mul (r j : ℕ) : wd r (2 * j) = Nat.walshSign r j := by
  simp [wd]

theorem wd_two_mul_add_one (r j : ℕ) : wd r (2 * j + 1) = -Nat.walshSign r j := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  simp [wd, h1, h2]

theorem sum_wd (k r : ℕ) : ∑ i ∈ range (2 ^ (k + 1)), wd r i = 0 := by
  rw [pow_succ, mul_comm, sum_range_two_mul]
  simp [wd_two_mul, wd_two_mul_add_one]

theorem sum_wd_mul_wd (k r s : ℕ) (hr : r < 2 ^ k) (hs : s < 2 ^ k) :
    ∑ i ∈ range (2 ^ (k + 1)), wd r i * wd s i = if r = s then (2 : ℤ) ^ (k + 1) else 0 := by
  rw [pow_succ, mul_comm, sum_range_two_mul]
  simp only [wd_two_mul, wd_two_mul_add_one, neg_mul_neg, ← two_mul, ← mul_sum,
    Nat.sum_walshSign_mul k r s hr hs]
  split_ifs <;> ring

/-- For `k < l`, the function of level `k` (read through the cells of level `l + 1`) is orthogonal
to the function of level `l`. -/
theorem sum_wd_div_mul_wd (k l r s : ℕ) (hkl : k < l) :
    ∑ i ∈ range (2 ^ (l + 1)), wd r (i / 2 ^ (l - k)) * wd s i = 0 := by
  rw [pow_succ, mul_comm, sum_range_two_mul]
  refine sum_eq_zero fun j _ ↦ ?_
  have hd : (2 * j + 1) / 2 ^ (l - k) = (2 * j) / 2 ^ (l - k) := by
    obtain ⟨d, hd⟩ : ∃ d, l - k = d + 1 := ⟨l - k - 1, by omega⟩
    rw [hd, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  rw [hd, wd_two_mul, wd_two_mul_add_one]
  ring

end ScottishBook86Walsh
open MeasureTheory Set Finset intervalIntegral
open scoped Interval

namespace ScottishBook86Walsh

/-- Index of the dyadic cell of level `L` of `[0, b)` containing `x`. -/
noncomputable def cell (b : ℝ) (L : ℕ) (x : ℝ) : ℕ := ⌊2 ^ L * x / b⌋₊

theorem cell_eq_of_mem {b : ℝ} (hb : 0 < b) {L i : ℕ} {x : ℝ} (h1 : i * b / 2 ^ L ≤ x)
    (h2 : x < (i + 1) * b / 2 ^ L) : cell b L x = i := by
  have hL : (0 : ℝ) < 2 ^ L := by positivity
  have hx0 : 0 ≤ x := le_trans (by positivity) h1
  unfold cell
  rw [Nat.floor_eq_iff (by positivity)]
  rw [div_le_iff₀ hL] at h1
  rw [lt_div_iff₀ hL] at h2
  constructor
  · rw [le_div_iff₀ hb]; linarith
  · rw [div_lt_iff₀ hb]; linarith

theorem cell_div {b : ℝ} {k L : ℕ} (hkL : k ≤ L) (x : ℝ) :
    cell b k x = cell b L x / 2 ^ (L - k) := by
  unfold cell
  rw [← Nat.floor_div_natCast]
  congr 1
  have : (2 : ℝ) ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [this]
  field_simp

/-- Integral over `[0, b]` of `g` times a step function constant on the dyadic cells of level `L`. -/
theorem integral_step {b : ℝ} (hb : 0 < b) (L : ℕ) (v : ℕ → ℝ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 b) :
    ∫ x in (0 : ℝ)..b, v (cell b L x) * g x =
      ∑ i ∈ range (2 ^ L), v i * ∫ x in (i * b / 2 ^ L)..((i + 1) * b / 2 ^ L), g x := by
  set a : ℕ → ℝ := fun i ↦ i * b / 2 ^ L with ha
  have hL : (0 : ℝ) < 2 ^ L := by positivity
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a (2 ^ L) = b := by simp [ha]
  have hmono : ∀ i, a i ≤ a (i + 1) := fun i ↦ by
    simp only [ha]; push_cast; gcongr; linarith
  have hsub : ∀ i < 2 ^ L, Ι (a i) (a (i + 1)) ⊆ Ι 0 b := by
    intro i hi
    rw [uIoc_of_le (hmono i), uIoc_of_le hb.le]
    refine Ioc_subset_Ioc ?_ ?_
    · simp only [ha]; positivity
    · rw [← haN]; simp only [ha]; push_cast; gcongr
      exact_mod_cast hi
  have hae : ∀ i, ∀ᵐ x ∂volume, x ∈ Ι (a i) (a (i + 1)) →
      v (cell b L x) * g x = v i * g x := by
    intro i
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a (i + 1) := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with x hx hmem
    rw [uIoc_of_le (hmono i)] at hmem
    have h1 : (i : ℝ) * b / 2 ^ L ≤ x := hmem.1.le
    have h2 : x ≤ ((i + 1 : ℕ) : ℝ) * b / 2 ^ L := hmem.2
    have h3 : x ≠ ((i + 1 : ℕ) : ℝ) * b / 2 ^ L := hx
    push_cast at h2 h3
    rw [cell_eq_of_mem hb h1 (lt_of_le_of_ne h2 h3)]
  have hint : ∀ i < 2 ^ L, IntervalIntegrable (fun x ↦ v (cell b L x) * g x) volume
      (a i) (a (i + 1)) := by
    intro i hi
    have h1 : IntervalIntegrable (fun x ↦ v i * g x) volume (a i) (a (i + 1)) :=
      (hg.mono_set' (hsub i hi)).const_mul (v i)
    rw [intervalIntegrable_iff] at h1 ⊢
    refine h1.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae i] with x hx hmem
    exact (hx hmem).symm
  have key := sum_integral_adjacent_intervals hint
  rw [ha0, haN] at key
  rw [← key]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_congr_ae (hae i), intervalIntegral.integral_const_mul]
  simp only [ha]
  push_cast
  rfl

end ScottishBook86Walsh

namespace ScottishBook86Walsh

open MeasureTheory Set Finset intervalIntegral
open scoped Interval

/-- Level of the index `n ≥ 1`. -/
def lvl (n : ℕ) : ℕ := Nat.log 2 n

/-- Row of the index `n ≥ 1` within its level. -/
def row (n : ℕ) : ℕ := n - 2 ^ lvl n

theorem row_lt {n : ℕ} (hn : n ≠ 0) : row n < 2 ^ lvl n := by
  have h1 := Nat.pow_log_le_self 2 hn
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [pow_succ] at h2
  unfold row lvl
  omega

theorem eq_of_lvl_row {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hl : lvl m = lvl n)
    (hr : row m = row n) : m = n := by
  have h1 := Nat.pow_log_le_self 2 hm
  have h2 := Nat.pow_log_le_self 2 hn
  unfold row lvl at *
  rw [hl] at hr h1
  omega

theorem lvl_two_pow_add {k r : ℕ} (hr : r < 2 ^ k) : lvl (2 ^ k + r) = k := by
  unfold lvl
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  constructor
  · omega
  · rw [pow_succ]; omega

theorem row_two_pow_add {k r : ℕ} (hr : r < 2 ^ k) : row (2 ^ k + r) = r := by
  unfold row
  rw [lvl_two_pow_add hr]
  omega

/-- The value of the `n`-th function on the dyadic cell `i` of level `L` (for `lvl n < L`). -/
def W (n L i : ℕ) : ℤ := if n = 0 then 1 else wd (row n) (i / 2 ^ (L - lvl n - 1))

/-- The `n`-th Walsh-type function on `[0, b)`, taking the values `±1`. -/
noncomputable def walsh (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else (wd (row n) (cell b (lvl n + 1) x) : ℝ)

@[simp]
theorem walsh_zero (b x : ℝ) : walsh b 0 x = 1 := if_pos rfl

theorem walsh_eq_W (b : ℝ) {n L : ℕ} (hL : lvl n < L) (x : ℝ) :
    walsh b n x = W n L (cell b L x) := by
  unfold walsh W
  split_ifs with h
  · simp
  · rw [cell_div (show lvl n + 1 ≤ L by omega) x, show L - (lvl n + 1) = L - lvl n - 1 by omega]

theorem abs_walsh_le (b : ℝ) (n : ℕ) (x : ℝ) : |walsh b n x| ≤ 1 := by
  unfold walsh wd
  split_ifs
  · simp
  · rcases Nat.walshSign_eq_one_or (row n) (cell b (lvl n + 1) x / 2) with h | h <;>
      simp [h]

theorem sum_W_mul_W_of_lt {m n L : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hlt : lvl m < lvl n)
    (hL : lvl n < L) : ∑ i ∈ range (2 ^ L), W m L i * W n L i = 0 := by
  have hsplit : 2 ^ L = 2 ^ (L - lvl n - 1) * 2 ^ (lvl n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : ∀ i, i / 2 ^ (L - lvl m - 1) = i / 2 ^ (L - lvl n - 1) / 2 ^ (lvl n - lvl m) := by
    intro i
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    omega
  have key := sum_range_mul_div (fun j ↦ wd (row m) (j / 2 ^ (lvl n - lvl m)) * wd (row n) j)
    (2 ^ (L - lvl n - 1)) (2 ^ (lvl n + 1)) (by positivity)
  try simp only at key
  simp only [W, if_neg hm, if_neg hn]
  simp_rw [hdiv]
  rw [hsplit, key, sum_wd_div_mul_wd _ _ _ _ hlt, smul_zero]

theorem sum_W_mul_W {m n L : ℕ} (hm : lvl m < L) (hn : lvl n < L) :
    ∑ i ∈ range (2 ^ L), W m L i * W n L i = if m = n then (2 : ℤ) ^ L else 0 := by
  rcases eq_or_ne m 0 with rfl | hm0 <;> rcases eq_or_ne n 0 with rfl | hn0
  · simp [W]
  · rw [if_neg (Ne.symm hn0)]
    have hsplit : 2 ^ L = 2 ^ (L - lvl n - 1) * 2 ^ (lvl n + 1) := by
      rw [← pow_add]; congr 1; omega
    have key := sum_range_mul_div (fun j ↦ wd (row n) j) (2 ^ (L - lvl n - 1)) (2 ^ (lvl n + 1))
      (by positivity)
    simp only [W, if_neg hn0, ↓reduceIte, one_mul]
    rw [hsplit, key, sum_wd, smul_zero]
  · rw [if_neg hm0]
    have hsplit : 2 ^ L = 2 ^ (L - lvl m - 1) * 2 ^ (lvl m + 1) := by
      rw [← pow_add]; congr 1; omega
    have key := sum_range_mul_div (fun j ↦ wd (row m) j) (2 ^ (L - lvl m - 1)) (2 ^ (lvl m + 1))
      (by positivity)
    simp only [W, if_neg hm0, ↓reduceIte, mul_one]
    rw [hsplit, key, sum_wd, smul_zero]
  · rcases lt_trichotomy (lvl m) (lvl n) with hlt | heq | hgt
    · rw [sum_W_mul_W_of_lt hm0 hn0 hlt hn, if_neg]
      rintro rfl; exact lt_irrefl _ hlt
    · have hsplit : 2 ^ L = 2 ^ (L - lvl n - 1) * 2 ^ (lvl n + 1) := by
        rw [← pow_add]; congr 1; omega
      have key := sum_range_mul_div (fun j ↦ wd (row m) j * wd (row n) j) (2 ^ (L - lvl n - 1))
        (2 ^ (lvl n + 1)) (by positivity)
      try simp only at key
      simp only [W, if_neg hm0, if_neg hn0, heq]
      rw [hsplit, key, sum_wd_mul_wd _ _ _ (heq ▸ row_lt hm0) (row_lt hn0)]
      by_cases hmn : m = n
      · subst hmn
        simp only [if_true, nsmul_eq_mul]
        push_cast
        rw [← pow_add]; congr 1; omega
      · rw [if_neg hmn, if_neg (fun h ↦ hmn (eq_of_lvl_row hm0 hn0 heq h)), smul_zero]
    · rw [sum_congr rfl fun i _ ↦ mul_comm (W m L i) (W n L i),
        sum_W_mul_W_of_lt hn0 hm0 hgt hm, if_neg]
      rintro rfl; exact lt_irrefl _ hgt

theorem integral_walsh_mul_walsh {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    ∫ x in (0 : ℝ)..b, walsh b m x * walsh b n x = if m = n then b else 0 := by
  set L := max (lvl m) (lvl n) + 1
  have hm : lvl m < L := by omega
  have hn : lvl n < L := by omega
  have key := integral_step hb L (fun i ↦ ((W m L i * W n L i : ℤ) : ℝ)) (g := fun _ ↦ (1 : ℝ))
    intervalIntegrable_const
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at key
  have h1 : ∀ x, walsh b m x * walsh b n x =
      ((W m L (cell b L x) * W n L (cell b L x) : ℤ) : ℝ) := by
    intro x
    rw [walsh_eq_W b hm, walsh_eq_W b hn]
    push_cast; ring
  simp_rw [h1]
  rw [key]
  have h2 : ∀ i ∈ range (2 ^ L), ((W m L i * W n L i : ℤ) : ℝ) *
      (((i : ℝ) + 1) * b / 2 ^ L - i * b / 2 ^ L) = (b / 2 ^ L) * ((W m L i * W n L i : ℤ) : ℝ) :=
    fun i _ ↦ by ring
  rw [sum_congr rfl h2, ← mul_sum, ← Int.cast_sum, sum_W_mul_W hm hn]
  split_ifs
  · push_cast; field_simp
  · simp

/-- The non-constant functions have zero mean. -/
theorem integral_walsh_eq_zero {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : m ≠ 0) :
    ∫ y in (0 : ℝ)..b, walsh b m y = 0 := by
  simpa [hm] using integral_walsh_mul_walsh hb m 0

/-- Inversion of the Walsh–Sylvester matrix. -/
theorem eq_zero_of_sum_walshSign {k : ℕ} {d : ℕ → ℝ}
    (h : ∀ r < 2 ^ k, ∑ j ∈ range (2 ^ k), (Nat.walshSign r j : ℝ) * d j = 0) :
    ∀ s < 2 ^ k, d s = 0 := by
  intro s hs
  have key : ∑ r ∈ range (2 ^ k), (Nat.walshSign r s : ℝ) *
      ∑ j ∈ range (2 ^ k), (Nat.walshSign r j : ℝ) * d j = 0 :=
    sum_eq_zero fun r hr ↦ by rw [h r (mem_range.1 hr), mul_zero]
  simp_rw [mul_sum] at key
  rw [sum_comm] at key
  have h2 : ∀ j ∈ range (2 ^ k), ∑ r ∈ range (2 ^ k),
      (Nat.walshSign r s : ℝ) * ((Nat.walshSign r j : ℝ) * d j) =
      (if s = j then (2 : ℝ) ^ k else 0) * d j := by
    intro j hj
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    congr 1
    have := Nat.sum_walshSign_mul_left k s j hs (mem_range.1 hj)
    rw [← Int.cast_inj (α := ℝ)] at this
    push_cast at this
    rw [this]
  rw [sum_congr rfl h2] at key
  simp only [ite_mul, zero_mul, sum_ite_eq, Finset.mem_range, if_pos hs] at key
  exact (mul_eq_zero.1 key).resolve_left (by positivity)

end ScottishBook86Walsh

namespace ScottishBook86Walsh

open MeasureTheory Set Finset intervalIntegral
open scoped Interval

theorem walsh_two_pow_add (b : ℝ) {k r : ℕ} (hr : r < 2 ^ k) (x : ℝ) :
    walsh b (2 ^ k + r) x = (wd r (cell b (k + 1) x) : ℝ) := by
  have h0 : 2 ^ k + r ≠ 0 := by positivity
  simp only [walsh, if_neg h0, lvl_two_pow_add hr, row_two_pow_add hr]

/-- Completeness of the Walsh-type system on `[0, b)`: a function orthogonal to all of it has
zero integral over every dyadic cell. -/
theorem integral_cell_eq_zero {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 b) (h : ∀ n, ∫ x in (0 : ℝ)..b, walsh b n x * g x = 0) :
    ∀ k, ∀ j : ℕ, j < 2 ^ k →
      ∫ x in ((j : ℝ) * b / 2 ^ k)..(((j : ℝ) + 1) * b / 2 ^ k), g x = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [pow_zero, Nat.lt_one_iff] at hj
    subst hj
    simpa [walsh] using h 0
  | succ k ih =>
    set c : ℕ → ℝ := fun i ↦
      ∫ x in ((i : ℝ) * b / 2 ^ (k + 1))..(((i : ℝ) + 1) * b / 2 ^ (k + 1)), g x with hc
    have hL : (0 : ℝ) < 2 ^ k := by positivity
    have hadd : ∀ j < 2 ^ k, c (2 * j) + c (2 * j + 1) = 0 := by
      intro j hj
      rw [← ih j hj]
      have e1 : ((2 * j : ℕ) : ℝ) * b / 2 ^ (k + 1) = (j : ℝ) * b / 2 ^ k := by
        push_cast; rw [pow_succ]; field_simp
      have e2 : ((2 * j : ℕ) : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      have e3 : (((2 * j + 1 : ℕ) : ℝ) + 1) * b / 2 ^ (k + 1) = ((j : ℝ) + 1) * b / 2 ^ k := by
        push_cast; rw [pow_succ]; field_simp; ring
      have hj1 : 2 * j < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have hj2 : 2 * j + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
      have i1 := hg.mono_set (Set.uIcc_dyadic_subset hb hj1)
      have i2 := hg.mono_set (Set.uIcc_dyadic_subset hb hj2)
      simp only [hc]
      rw [e2] at i1 ⊢
      rw [integral_add_adjacent_intervals i1 i2, ← e1, ← e3]
    have hrow : ∀ r < 2 ^ k,
        ∑ j ∈ range (2 ^ k), (Nat.walshSign r j : ℝ) * (c (2 * j) - c (2 * j + 1)) = 0 := by
      intro r hr
      have h1 := h (2 ^ k + r)
      simp_rw [walsh_two_pow_add b hr] at h1
      have key := integral_step hb (k + 1) (fun i ↦ (wd r i : ℝ)) hg
      try simp only at key
      rw [key, show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring, sum_range_two_mul] at h1
      rw [← h1]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [wd_two_mul, wd_two_mul_add_one]
      simp only [hc]
      push_cast
      ring
    have hd := eq_zero_of_sum_walshSign hrow
    intro j hj
    obtain ⟨j', rfl | rfl⟩ := Nat.even_or_odd' j
    · have hj' : j' < 2 ^ k := by rw [pow_succ] at hj; omega
      have := hd j' hj'
      have := hadd j' hj'
      show c (2 * j') = 0
      linarith
    · have hj' : j' < 2 ^ k := by rw [pow_succ] at hj; omega
      have := hd j' hj'
      have := hadd j' hj'
      show c (2 * j' + 1) = 0
      linarith

end ScottishBook86Walsh
