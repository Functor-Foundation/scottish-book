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
import FormalConjectures.ScottishBook.«121»

/-!
# Scottish Book Problem 121: an everywhere divergent trigonometric series

Proof of `ScottishBook121.scottish_book_121` by a self-contained block (gliding hump)
construction, not the explicit example of Akita–Goto–Kano (`blueprint/121.md` in the Funktor
notes). A block of length `M` with carrier `N` and centre `x₀` has the coefficients `cos(j x₀) / M`, `sin(j x₀) / M` at the
frequencies `N + j`, `j < M`; its contribution to the partial sums is the average of
`cos(N x + j (x - x₀))`, which is `1/8`-close to `cos(N x)` when `x` is within `1 / (8M)` of `x₀`
modulo `2π`. Each window gets two blocks with carriers `N` and `2N`; since
`cos 2Nx = 2 cos² Nx - 1`, one of them moves the partial sums by at least `3/8`. The windows of
stage `r` (`M = 2^r`, `64 · 2^r` centres) cover the circle, so the partial sums diverge everywhere,
while `∑ |aₖ|^(2+ε) + |bₖ|^(2+ε)` is bounded by `∑ₚ 4 (128 / (p + 64))^(1+ε) < ∞`. The same
series gives the variant `log`: the `p`-th pair contributes `2 / M` to `∑ (aₖ² + bₖ²)` and sits at
indices `k ≥ 4^(p+1) - 1`, where `log (k + 2) > p + 1`.
-/

open Finset Real

namespace Funktor.ScottishBook121

/-- The stage of the `p`-th pair of blocks: stage `r` holds `64 · 2^r` pairs. -/
def stage (p : ℕ) : ℕ := Nat.log 2 (p / 64 + 1)

/-- The length `M = 2^r` of the blocks of the `p`-th pair. -/
def Mb (p : ℕ) : ℕ := 2 ^ stage p

/-- The carrier `N = 4^(p+1)` of the `p`-th pair (the second block has carrier `2N`). -/
def car (p : ℕ) : ℕ := 4 ^ (p + 1)

lemma Mb_pos (p : ℕ) : 0 < Mb p := by unfold Mb; positivity

lemma Mb_le (p : ℕ) : Mb p ≤ p / 64 + 1 := Nat.pow_log_le_self 2 (by omega)

lemma lt_two_mul_Mb (p : ℕ) : p / 64 + 1 < 2 * Mb p := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p / 64 + 1)
  rw [pow_succ] at this
  unfold Mb stage
  linarith

lemma succ_le_car (p : ℕ) : p + 1 ≤ car p := by
  unfold car
  exact (Nat.lt_pow_self (by norm_num)).le

lemma Mb_le_car (p : ℕ) : Mb p ≤ car p := (Mb_le p).trans (by have := succ_le_car p; omega)

lemma car_succ (p : ℕ) : car (p + 1) = 4 * car p := by unfold car; ring

/-- The two blocks of the pair `p`, as index ranges: `[car p - 1, car p - 1 + Mb p)` and
`[2 car p - 1, 2 car p - 1 + Mb p)`. -/
def blkStart (p : ℕ) (e : Fin 2) : ℕ := (e.val + 1) * car p - 1

/-- The centre of the window of the `p`-th pair. -/
noncomputable def ctr (p : ℕ) : ℝ :=
  2 * π * ((p - 64 * (2 ^ stage p - 1) : ℕ) : ℝ) / (64 * Mb p)

/-- The `p`-th pair's block `e`, evaluated at index `k` (cosine part). -/
noncomputable def blkA (p : ℕ) (e : Fin 2) (k : ℕ) : ℝ :=
  if blkStart p e ≤ k ∧ k < blkStart p e + Mb p then
    (1 / (Mb p : ℝ)) * cos (((k - blkStart p e : ℕ) : ℝ) * ctr p) else 0

/-- Sine part. -/
noncomputable def blkB (p : ℕ) (e : Fin 2) (k : ℕ) : ℝ :=
  if blkStart p e ≤ k ∧ k < blkStart p e + Mb p then
    (1 / (Mb p : ℝ)) * sin (((k - blkStart p e : ℕ) : ℝ) * ctr p) else 0

/-- The coefficients: the sum of all blocks (at most one is nonzero at each index). -/
noncomputable def a (k : ℕ) : ℝ := ∑ p ∈ range (k + 1), ∑ e : Fin 2, blkA p e k
noncomputable def b (k : ℕ) : ℝ := ∑ p ∈ range (k + 1), ∑ e : Fin 2, blkB p e k

/-- Blocks are disjoint: an index lies in at most one block. -/
lemma blk_unique {p q : ℕ} {e f : Fin 2} {k : ℕ}
    (h1 : blkStart p e ≤ k ∧ k < blkStart p e + Mb p)
    (h2 : blkStart q f ≤ k ∧ k < blkStart q f + Mb q) : p = q ∧ e = f := by
  -- the blocks of `p` lie in `[car p - 1, 3 car p - 1)` and `3 car p ≤ car (p + 1)`
  have hlo : ∀ p e, car p - 1 ≤ blkStart p e := fun p e ↦ by
    unfold blkStart; have := e.isLt; have := succ_le_car p
    exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_left _ (by omega)) 1
  have hhi : ∀ p e, blkStart p e + Mb p ≤ 3 * car p - 1 := fun p e ↦ by
    unfold blkStart
    have he : e.val ≤ 1 := by omega
    have hM := Mb_le_car p
    have hc := succ_le_car p
    have : (e.val + 1) * car p ≤ 2 * car p := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpq : p = q := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · -- block of `p` ends before block of `q` starts
      have h3 : 3 * car p ≤ car q := by
        have : car (p + 1) ≤ car q := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [car_succ] at this; omega
      have := hhi p e; have := hlo q f; have := succ_le_car p
      omega
    · have h3 : 3 * car q ≤ car p := by
        have : car (q + 1) ≤ car p := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [car_succ] at this; omega
      have := hhi q f; have := hlo p e; have := succ_le_car q
      omega
  subst hpq
  refine ⟨rfl, Fin.ext ?_⟩
  have hM := Mb_le_car p
  have hc := succ_le_car p
  unfold blkStart at h1 h2
  rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with he | he <;>
    rcases Fin.exists_fin_two.1 ⟨f, rfl⟩ with hf | hf <;> subst he hf <;> simp at h1 h2 ⊢ <;> omega

lemma le_blkStart (p : ℕ) (e : Fin 2) : p ≤ blkStart p e := by
  unfold blkStart; have := succ_le_car p; have := e.isLt
  have : car p ≤ (e.val + 1) * car p := Nat.le_mul_of_pos_left _ (by omega)
  omega

lemma a_eq {p : ℕ} {e : Fin 2} {k : ℕ} (hk : blkStart p e ≤ k ∧ k < blkStart p e + Mb p) :
    a k = (1 / (Mb p : ℝ)) * cos (((k - blkStart p e : ℕ) : ℝ) * ctr p) := by
  have hp : p ∈ range (k + 1) := mem_range.2 (by have := le_blkStart p e; omega)
  rw [a, sum_eq_single p, sum_eq_single e]
  · simp [blkA, hk]
  · intro f _ hf; simp only [blkA]; rw [if_neg]; intro h; exact hf (blk_unique hk h).2.symm
  · simp
  · intro q _ hq
    refine sum_eq_zero fun f _ ↦ ?_
    simp only [blkA]; rw [if_neg]; intro h; exact hq (blk_unique hk h).1.symm
  · intro h; exact absurd hp h

lemma b_eq {p : ℕ} {e : Fin 2} {k : ℕ} (hk : blkStart p e ≤ k ∧ k < blkStart p e + Mb p) :
    b k = (1 / (Mb p : ℝ)) * sin (((k - blkStart p e : ℕ) : ℝ) * ctr p) := by
  have hp : p ∈ range (k + 1) := mem_range.2 (by have := le_blkStart p e; omega)
  rw [b, sum_eq_single p, sum_eq_single e]
  · simp [blkB, hk]
  · intro f _ hf; simp only [blkB]; rw [if_neg]; intro h; exact hf (blk_unique hk h).2.symm
  · simp
  · intro q _ hq
    refine sum_eq_zero fun f _ ↦ ?_
    simp only [blkB]; rw [if_neg]; intro h; exact hq (blk_unique hk h).1.symm
  · intro h; exact absurd hp h

/-- The partial sums of the series. -/
noncomputable def S (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (a k * cos ((k + 1 : ℝ) * x) + b k * sin ((k + 1 : ℝ) * x))

/-- Over a block the partial sums grow by an average of shifted cosines. -/
lemma S_blk (p : ℕ) (e : Fin 2) (x : ℝ) :
    S x (blkStart p e + Mb p) - S x (blkStart p e) = (1 / (Mb p : ℝ)) *
      ∑ j ∈ range (Mb p), cos (((blkStart p e : ℝ) + 1) * x + j * (x - ctr p)) := by
  unfold S
  rw [sum_range_add, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hk : blkStart p e ≤ blkStart p e + j ∧ blkStart p e + j < blkStart p e + Mb p :=
    ⟨by omega, by simpa using mem_range.1 hj⟩
  rw [a_eq hk, b_eq hk, Nat.add_sub_cancel_left]
  push_cast
  rw [show ((blkStart p e : ℝ) + 1) * x + j * (x - ctr p) =
      ((blkStart p e : ℝ) + j + 1) * x - j * ctr p by ring, cos_sub]
  ring

/-- In a window of width `1 / (8 M)` the average of `M` shifted cosines is `1/8`-close to the
first. -/
lemma abs_avg_sub_cos_le {M : ℕ} (hM : 0 < M) (A t : ℝ) (ht : |t| ≤ 1 / (8 * M)) (m : ℤ) :
    |(1 / (M : ℝ)) * ∑ j ∈ range M, cos (A + j * (t + 2 * π * m)) - cos A| ≤ 1 / 8 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hper : ∀ j : ℕ, cos (A + j * (t + 2 * π * m)) = cos (A + j * t) := fun j ↦ by
    rw [show A + j * (t + 2 * π * m) = A + j * t + ((j * m : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      cos_add_int_mul_two_pi]
  simp_rw [hper]
  have hrw : (1 / (M : ℝ)) * ∑ j ∈ range M, cos (A + j * t) - cos A =
      (1 / (M : ℝ)) * ∑ j ∈ range M, (cos (A + j * t) - cos A) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, one_div,
      inv_mul_cancel₀ hM'.ne', one_mul]
  rw [hrw, abs_mul, abs_of_pos (by positivity)]
  calc (1 / (M : ℝ)) * |∑ j ∈ range M, (cos (A + j * t) - cos A)|
      ≤ (1 / (M : ℝ)) * ∑ j ∈ range M, (1 / 8 : ℝ) := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
        refine (abs_cos_sub_cos_le _ _).trans ?_
        rw [show A + j * t - A = j * t by ring, abs_mul, Nat.abs_cast]
        have hj : (j : ℝ) ≤ M := by exact_mod_cast (mem_range.1 hj).le
        calc (j : ℝ) * |t| ≤ M * (1 / (8 * M)) := mul_le_mul hj ht (abs_nonneg _) hM'.le
          _ = 1 / 8 := by field_simp
    _ = 1 / 8 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

lemma stage_eq {r i : ℕ} (hi : i < 64 * 2 ^ r) : stage (64 * (2 ^ r - 1) + i) = r := by
  unfold stage
  have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hdiv : (64 * (2 ^ r - 1) + i) / 64 = 2 ^ r - 1 + i / 64 := Nat.mul_add_div (by norm_num) _ _
  have hi' : i / 64 < 2 ^ r := Nat.div_lt_of_lt_mul (by linarith)
  rw [hdiv, Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩), pow_succ]
  omega

/-- Every point lies, modulo `2π`, in the window of some pair `p ≥ P`. -/
lemma exists_pair (x : ℝ) (P : ℕ) :
    ∃ p, P ≤ p ∧ ∃ t : ℝ, ∃ m : ℤ, x - ctr p = t + 2 * π * m ∧ |t| ≤ 1 / (8 * (Mb p : ℝ)) := by
  have hr : P ≤ 64 * (2 ^ P - 1) := by
    have := Nat.lt_two_pow_self (n := P); omega
  set M : ℕ := 2 ^ P with hMdef
  have hM : (0 : ℝ) < M := by positivity
  set x' := toIcoMod two_pi_pos 0 x
  have hx' : x' ∈ Set.Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  simp only [zero_add] at hx'
  set i := ⌊x' * (64 * M) / (2 * π)⌋₊ with hidef
  have hpi := Real.pi_pos
  have hnn : 0 ≤ x' * (64 * M) / (2 * π) :=
    div_nonneg (mul_nonneg hx'.1 (by positivity)) (by positivity)
  have hi : i < 64 * M := by
    have : x' * (64 * M) / (2 * π) < 64 * M := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [hx'.2]
    exact (Nat.floor_lt hnn).2 (by push_cast; exact this)
  set p := 64 * (2 ^ P - 1) + i
  have hst : stage p = P := stage_eq hi
  have hMb : Mb p = M := by unfold Mb; rw [hst]
  have hidx : p - 64 * (2 ^ stage p - 1) = i := by rw [hst]; omega
  refine ⟨p, by omega, x' - ctr p, toIcoDiv two_pi_pos 0 x, ?_, ?_⟩
  · have := self_sub_toIcoMod two_pi_pos 0 x
    rw [zsmul_eq_mul] at this
    linarith
  · unfold ctr
    rw [hidx, hMb]
    have h1 : (i : ℝ) ≤ x' * (64 * M) / (2 * π) := Nat.floor_le hnn
    have h2 : x' * (64 * M) / (2 * π) < i + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    have h4 := Real.pi_le_four
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      have : 2 * π * i / (64 * M) ≤ x' := by rw [div_le_iff₀ (by positivity)]; linarith
      have : (0 : ℝ) ≤ 1 / (8 * M) := by positivity
      linarith
    · rw [sub_le_iff_le_add]
      have : x' ≤ 2 * π * i / (64 * M) + 2 * π / (64 * M) := by
        rw [← add_div, le_div_iff₀ (by positivity)]; nlinarith
      have : 2 * π / (64 * M) ≤ 1 / (8 * M) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith

lemma cast_blkStart_add_one (p : ℕ) (e : Fin 2) :
    ((blkStart p e : ℝ) + 1) = ((e.val + 1) * car p : ℕ) := by
  have : 1 ≤ (e.val + 1) * car p :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := succ_le_car p; omega))
  unfold blkStart
  rw [Nat.cast_sub this]; push_cast; ring

/-- The series diverges at every point. -/
lemma not_tendsto (x L : ℝ) : ¬ Filter.Tendsto (S x) Filter.atTop (nhds L) := by
  intro hL
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hL (3 / 16) (by norm_num)
  obtain ⟨p, hp, t, m, hx, ht⟩ := exists_pair x K₀
  have hdiff : ∀ e, |S x (blkStart p e + Mb p) - S x (blkStart p e)| < 3 / 8 := fun e ↦ by
    have h1 := hK₀ (blkStart p e + Mb p) (by have := le_blkStart p e; omega)
    have h2 := hK₀ (blkStart p e) (by have := le_blkStart p e; omega)
    rw [Real.dist_eq] at h1 h2
    calc |S x (blkStart p e + Mb p) - S x (blkStart p e)|
        ≤ |S x (blkStart p e + Mb p) - L| + |S x (blkStart p e) - L| := by
          rw [← abs_neg (S x (blkStart p e) - L)]
          exact (abs_add_le _ _).trans_eq' (by ring_nf)
      _ < 3 / 16 + 3 / 16 := add_lt_add h1 h2
      _ = 3 / 8 := by norm_num
  have hclose : ∀ e, |S x (blkStart p e + Mb p) - S x (blkStart p e) -
      cos (((e.val + 1) * car p : ℕ) * x)| ≤ 1 / 8 := fun e ↦ by
    rw [S_blk, hx, ← cast_blkStart_add_one]
    exact abs_avg_sub_cos_le (Mb_pos p) _ t ht m
  set c := cos ((car p : ℝ) * x)
  have hc0 : cos (((((0 : Fin 2).val + 1) * car p : ℕ) : ℝ) * x) = c := by simp [c]
  have hc1 : cos (((((1 : Fin 2).val + 1) * car p : ℕ) : ℝ) * x) = 2 * c ^ 2 - 1 := by
    simp only [Fin.val_one, c]
    rw [← cos_two_mul]
    congr 1
    push_cast
    ring
  by_cases hc : 1 / 2 ≤ |c|
  · have h1 := hclose 0
    have h2 := hdiff 0
    rw [hc0] at h1
    set D := S x (blkStart p 0 + Mb p) - S x (blkStart p 0)
    have h3 : |c| - |D| ≤ |c - D| := abs_sub_abs_le_abs_sub c D
    rw [abs_sub_comm c D] at h3
    linarith
  · push Not at hc
    have hc2 : 1 / 2 < |2 * c ^ 2 - 1| := by
      have : c ^ 2 < 1 / 4 := by nlinarith [abs_nonneg c, sq_abs c]
      rw [abs_of_neg (by linarith)]; linarith
    have h1 := hclose 1
    have h2 := hdiff 1
    rw [hc1] at h1
    set D := S x (blkStart p 1 + Mb p) - S x (blkStart p 1)
    set c' := 2 * c ^ 2 - 1
    have h3 : |c'| - |D| ≤ |c' - D| := abs_sub_abs_le_abs_sub c' D
    rw [abs_sub_comm c' D] at h3
    linarith

lemma a_eq_zero {k : ℕ} (hk : ∀ p e, ¬ (blkStart p e ≤ k ∧ k < blkStart p e + Mb p)) : a k = 0 :=
  sum_eq_zero fun p _ ↦ sum_eq_zero fun e _ ↦ by simp only [blkA]; rw [if_neg (hk p e)]

lemma b_eq_zero {k : ℕ} (hk : ∀ p e, ¬ (blkStart p e ≤ k ∧ k < blkStart p e + Mb p)) : b k = 0 :=
  sum_eq_zero fun p _ ↦ sum_eq_zero fun e _ ↦ by simp only [blkB]; rw [if_neg (hk p e)]

lemma Mb_gt (p : ℕ) : ((p : ℝ) + 64) / 128 < Mb p := by
  have h1 := lt_two_mul_Mb p
  have h2 : p < 64 * (p / 64 + 1) := Nat.lt_mul_div_succ p (by norm_num)
  have : p + 64 < 128 * Mb p := by omega
  rw [div_lt_iff₀ (by norm_num)]
  exact_mod_cast (by linarith : p + 64 < Mb p * 128)

/-- The coefficients lie in `ℓ^(2+ε)` for every `ε > 0`. -/
lemma summable_coeff {ε : ℝ} (hε : 0 < ε) :
    Summable fun k ↦ |a k| ^ (2 + ε) + |b k| ^ (2 + ε) := by
  set q := 2 + ε
  have hq : 0 < q := by positivity
  set w : ℕ → ℝ := fun p ↦ 2 * (1 / (Mb p : ℝ)) ^ q
  have hfk : ∀ k, |a k| ^ q + |b k| ^ q ≤
      ∑ p ∈ range (k + 1), ∑ e : Fin 2,
        if blkStart p e ≤ k ∧ k < blkStart p e + Mb p then w p else 0 := by
    intro k
    by_cases h : ∃ p e, blkStart p e ≤ k ∧ k < blkStart p e + Mb p
    · obtain ⟨p, e, hk⟩ := h
      have hp : p ∈ range (k + 1) := mem_range.2 (by have := le_blkStart p e; omega)
      have hM : (0 : ℝ) < Mb p := by exact_mod_cast Mb_pos p
      have hbd : ∀ y : ℝ, |y| ≤ 1 → |(1 / (Mb p : ℝ)) * y| ^ q ≤ (1 / (Mb p : ℝ)) ^ q := by
        intro y hy
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hy
      calc |a k| ^ q + |b k| ^ q ≤ w p := by
            rw [a_eq hk, b_eq hk]
            have h1 := hbd (cos (((k - blkStart p e : ℕ) : ℝ) * ctr p)) (abs_cos_le_one _)
            have h2 := hbd (sin (((k - blkStart p e : ℕ) : ℝ) * ctr p)) (abs_sin_le_one _)
            simp only [w]; linarith
        _ = ∑ e' : Fin 2, if blkStart p e' ≤ k ∧ k < blkStart p e' + Mb p then w p else 0 := by
            rw [sum_eq_single e]
            · rw [if_pos hk]
            · intro f _ hf; rw [if_neg]; intro h'; exact hf (blk_unique hk h').2.symm
            · simp
        _ ≤ _ := single_le_sum (f := fun p' ↦ ∑ e' : Fin 2,
              if blkStart p' e' ≤ k ∧ k < blkStart p' e' + Mb p' then w p' else 0)
              (fun p' _ ↦ sum_nonneg fun e' _ ↦ by split_ifs <;> positivity) hp
    · push Not at h
      rw [a_eq_zero fun p e h' ↦ absurd h'.2 (not_lt.2 (h p e h'.1)),
        b_eq_zero fun p e h' ↦ absurd h'.2 (not_lt.2 (h p e h'.1)), abs_zero,
        Real.zero_rpow hq.ne', add_zero]
      exact sum_nonneg fun p _ ↦ sum_nonneg fun e _ ↦ by split_ifs <;> positivity
  -- the bound on the weights
  have hsum : Summable fun p : ℕ ↦ 4 * (128 / ((p : ℝ) + 64)) ^ (1 + ε) := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (1 + ε))⁻¹ :=
      Real.summable_nat_rpow_inv.2 (by linarith)
    have h2 := (summable_nat_add_iff 64).2 h1
    refine (h2.mul_left (4 * 128 ^ (1 + ε))).congr fun p ↦ ?_
    push_cast
    rw [Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv]
    ring
  have hblock : ∀ p, 2 * (Mb p : ℝ) * w p ≤ 4 * (128 / ((p : ℝ) + 64)) ^ (1 + ε) := by
    intro p
    have hM : (0 : ℝ) < Mb p := by exact_mod_cast Mb_pos p
    have hsplit : (Mb p : ℝ) * (1 / (Mb p : ℝ)) ^ q = (1 / (Mb p : ℝ)) ^ (1 + ε) := by
      rw [show q = 1 + (1 + ε) by simp only [q]; ring, Real.rpow_add (by positivity), Real.rpow_one]
      field_simp
    have hle : (1 / (Mb p : ℝ)) ^ (1 + ε) ≤ (128 / ((p : ℝ) + 64)) ^ (1 + ε) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      rw [div_le_div_iff₀ hM (by positivity)]
      have := Mb_gt p
      rw [div_lt_iff₀ (by norm_num)] at this
      linarith
    calc 2 * (Mb p : ℝ) * w p = 4 * ((Mb p : ℝ) * (1 / (Mb p : ℝ)) ^ q) := by simp only [w]; ring
      _ ≤ _ := by rw [hsplit]; gcongr
  refine summable_of_sum_range_le (c := ∑' p : ℕ, 4 * (128 / ((p : ℝ) + 64)) ^ (1 + ε))
    (fun k ↦ by positivity) fun K ↦ ?_
  calc ∑ k ∈ range K, (|a k| ^ q + |b k| ^ q)
      ≤ ∑ k ∈ range K, ∑ p ∈ range K, ∑ e : Fin 2,
          if blkStart p e ≤ k ∧ k < blkStart p e + Mb p then w p else 0 := by
        refine sum_le_sum fun k hk ↦ (hfk k).trans ?_
        refine sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ mem_range.2 (by have := mem_range.1 hx; have := mem_range.1 hk; omega))
          fun p _ _ ↦ sum_nonneg fun e _ ↦ by split_ifs <;> positivity
    _ = ∑ p ∈ range K, ∑ e : Fin 2, ∑ k ∈ range K,
          if blkStart p e ≤ k ∧ k < blkStart p e + Mb p then w p else 0 := by
        rw [sum_comm]; exact sum_congr rfl fun p _ ↦ sum_comm
    _ ≤ ∑ p ∈ range K, 2 * (Mb p : ℝ) * w p := by
        refine sum_le_sum fun p _ ↦ ?_
        calc ∑ e : Fin 2, ∑ k ∈ range K,
              (if blkStart p e ≤ k ∧ k < blkStart p e + Mb p then w p else 0)
            ≤ ∑ e : Fin 2, (Mb p : ℝ) * w p := by
              refine sum_le_sum fun e _ ↦ ?_
              rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              · have : (range K).filter (fun k ↦ blkStart p e ≤ k ∧ k < blkStart p e + Mb p) ⊆
                    Ico (blkStart p e) (blkStart p e + Mb p) := fun k hk ↦ by
                  rw [mem_filter] at hk; exact mem_Ico.2 hk.2
                have := card_le_card this
                rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
                exact_mod_cast this
          _ = 2 * (Mb p : ℝ) * w p := by simp; ring
    _ ≤ ∑ p ∈ range K, 4 * (128 / ((p : ℝ) + 64)) ^ (1 + ε) := sum_le_sum fun p _ ↦ hblock p
    _ ≤ ∑' p : ℕ, 4 * (128 / ((p : ℝ) + 64)) ^ (1 + ε) :=
        hsum.sum_le_tsum _ fun p _ ↦ by positivity

/-- **Problem 121**: a trigonometric series diverging everywhere with coefficients in `ℓ^(2+ε)` for
every `ε > 0`. -/
theorem scottish_book_121 :
    ∃ a b : ℕ → ℝ, (∀ x : ℝ, ¬ ∃ L, Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (a k * Real.cos ((k + 1 : ℝ) * x) + b k * Real.sin ((k + 1 : ℝ) * x))) Filter.atTop
          (nhds L)) ∧
      ∀ ε > (0 : ℝ), Summable fun k ↦ |a k| ^ (2 + ε) + |b k| ^ (2 + ε) :=
  ⟨a, b, fun x ⟨L, hL⟩ ↦ not_tendsto x L hL, fun _ hε ↦ summable_coeff hε⟩

/-- Index of the `j`-th entry of block `e` of pair `p`. -/
def blkIdx : (Σ p : ℕ, Fin 2 × Fin (Mb p)) → ℕ := fun x ↦ blkStart x.1 x.2.1 + x.2.2

/-- Distinct entries of distinct blocks sit at distinct indices. -/
lemma blkIdx_injective : Function.Injective blkIdx := by
  rintro ⟨p, e, j⟩ ⟨q, f, i⟩ h
  simp only [blkIdx] at h
  have h2 : blkStart q f ≤ blkStart p e + j ∧ blkStart p e + j < blkStart q f + Mb q :=
    ⟨by omega, by omega⟩
  obtain ⟨rfl, rfl⟩ := blk_unique (k := blkStart p e + j) ⟨le_add_right le_rfl, by omega⟩ h2
  obtain rfl : j = i := Fin.ext (by omega)
  rfl

/-- The coefficients satisfy `∑ (aₖ² + bₖ²) / log (k + 2) < ∞`. -/
lemma summable_sq_div_log : Summable fun k ↦ (a k ^ 2 + b k ^ 2) / Real.log (k + 2) := by
  set F : ℕ → ℝ := fun k ↦ (a k ^ 2 + b k ^ 2) / Real.log (k + 2)
  have hF0 : ∀ k, 0 ≤ F k := fun k ↦
    div_nonneg (by positivity) (log_nonneg (by linarith [k.cast_nonneg (α := ℝ)]))
  refine (blkIdx_injective.summable_iff fun k hk ↦ ?_).1 ?_
  · have hk' : ∀ p e, ¬ (blkStart p e ≤ k ∧ k < blkStart p e + Mb p) := fun p e h ↦
      hk ⟨⟨p, e, ⟨k - blkStart p e, by omega⟩⟩, by simp only [blkIdx]; omega⟩
    simp [F, a_eq_zero hk', b_eq_zero hk']
  have hlog4 : 1 < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hterm : ∀ x, (F ∘ blkIdx) x ≤ 256 / ((x.1 : ℝ) + 1) ^ 2 / (2 * Mb x.1) := by
    rintro ⟨p, e, j⟩
    have hk : blkStart p e ≤ blkStart p e + j ∧ blkStart p e + j < blkStart p e + Mb p :=
      ⟨le_add_right le_rfl, by omega⟩
    have hM : (0 : ℝ) < Mb p := by exact_mod_cast Mb_pos p
    have hMg := Mb_gt p
    rw [div_lt_iff₀ (by norm_num)] at hMg
    have hcar : (4 : ℝ) ^ (p + 1) ≤ ((blkStart p e + j : ℕ) : ℝ) + 2 := by
      have := cast_blkStart_add_one p e
      have h2 : car p ≤ (e.val + 1) * car p := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (car p : ℝ) ≤ ((e.val + 1) * car p : ℕ) := by exact_mod_cast h2
      simp only [car] at h3 this; push_cast at h3 this ⊢; linarith [(j : ℕ).cast_nonneg (α := ℝ)]
    have hlog : ((p : ℝ) + 1) ≤ Real.log (((blkStart p e + j : ℕ) : ℝ) + 2) := by
      calc ((p : ℝ) + 1) ≤ ((p : ℝ) + 1) * Real.log 4 := by nlinarith
        _ = Real.log ((4 : ℝ) ^ (p + 1)) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ _ := Real.log_le_log (by positivity) hcar
    simp only [Function.comp, F, blkIdx, a_eq hk, b_eq hk, Nat.add_sub_cancel_left]
    rw [show ∀ u : ℝ, (1 / (Mb p : ℝ) * cos u) ^ 2 + (1 / (Mb p : ℝ) * sin u) ^ 2 =
      1 / (Mb p : ℝ) ^ 2 from fun u ↦ by rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq]; ring]
    push_cast at hlog ⊢
    rw [div_div, div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : ((p : ℝ) + 1) ^ 2 ≤ 128 * Mb p * Real.log ((blkStart p e : ℝ) + j + 2) := by
      nlinarith [mul_le_mul hlog (le_refl ((p : ℝ) + 1)) (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left this hM.le]
  refine (summable_sigma_of_nonneg fun _ ↦ hF0 _).2 ⟨fun _ ↦ .of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hF0 _) (fun p ↦ ?_)
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 256)
  have hM : (0 : ℝ) < Mb p := by exact_mod_cast Mb_pos p
  refine ((Summable.of_finite).tsum_le_tsum (fun y ↦ hterm ⟨p, y⟩) .of_finite).trans_eq ?_
  simp only [tsum_fintype, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- **Problem 121**, variant `log`: the same series also satisfies
`∑ (aₖ² + bₖ²) / log (k + 2) < ∞`. -/
theorem scottish_book_121.variants.log :
    type_of% ScottishBook121.scottish_book_121.variants.log :=
  ⟨a, b, fun x ⟨L, hL⟩ ↦ not_tendsto x L hL, summable_sq_div_log⟩

end Funktor.ScottishBook121
