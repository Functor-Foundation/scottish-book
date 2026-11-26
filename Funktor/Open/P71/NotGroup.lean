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
import Funktor.Open.P71.Sufficiency

/-!
# Scottish Book Problem 71: the permutations preserving densities do not form a group

This is a known result: the example is Coquet's [Co86, IV.1]. On each block `[2 M, 4 M)`,
`M = 2 ^ k`, the permutation `perm` interleaves the two halves of the block: it sends
`2 M + j` to `2 M + 2 j` and `3 M + j` to `2 M + 2 j + 1` (`j < M`). Its inverse sends the even
numbers of the block onto the first half and the odd numbers onto the second half.

Both halves of the statement are obtained from the characterisation `preservesDensity_iff`
(a permutation preserves densities iff it does not satisfy Coquet's condition) rather than by
Coquet's direct computation:

* `coquetCondition_inv`: the inverse satisfies Coquet's condition. For `N = 3 M` the set
  `{n | perm⁻¹ n < N}` is `[0, 2 M)` together with the even numbers of the block, the set `P` is
  the set of the odd numbers `2 M + 2 j + 1`, `j < M - 1`, and `φ p = p - 1`.
* `not_coquetCondition_perm`: `perm` does not satisfy Coquet's condition. For `N` in the block
  `[2 M, 4 M)` the set `{n | perm n < N}` is a union of three intervals, so a point `p` outside
  it that lies within `T` of a point of the set lies in one of three intervals of length `T`.
* `not_group : type_of% @scottish_book_71.variants.not_group`.
-/

open Filter Topology Finset

namespace Funktor.Open.P71

open ScottishBook71

/-- Half of the length of the dyadic block `[2 ^ K, 2 ^ (K + 1))` containing `n` (for `n ≥ 2`). -/
def halfBlock (n : ℕ) : ℕ := 2 ^ (Nat.log 2 n - 1)

theorem halfBlock_pos (n : ℕ) : 0 < halfBlock n := by
  unfold halfBlock; positivity

theorem halfBlock_bounds {n : ℕ} (hn : 2 ≤ n) : 2 * halfBlock n ≤ n ∧ n < 4 * halfBlock n := by
  have hK : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) hn
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 n = k + 1 := ⟨Nat.log 2 n - 1, by omega⟩
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [hk] at h1 h2
  have e : halfBlock n = 2 ^ k := by simp [halfBlock, hk]
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  rw [e]
  omega

theorem halfBlock_eq {n k : ℕ} (h1 : 2 * 2 ^ k ≤ n) (h2 : n < 4 * 2 ^ k) :
    halfBlock n = 2 ^ k := by
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  have : Nat.log 2 n = k + 1 := by
    rw [Nat.log_eq_iff (Or.inl (by omega))]
    omega
  simp [halfBlock, this]

theorem halfBlock_eq_of {n m : ℕ} (h1 : 2 * halfBlock n ≤ m) (h2 : m < 4 * halfBlock n) :
    halfBlock m = halfBlock n :=
  halfBlock_eq h1 h2

theorem halfBlock_tri (x n : ℕ) :
    2 * halfBlock x ≤ halfBlock n ∨ halfBlock x = halfBlock n ∨
      2 * halfBlock n ≤ halfBlock x := by
  unfold halfBlock
  generalize Nat.log 2 x - 1 = a
  generalize Nat.log 2 n - 1 = b
  rcases lt_trichotomy a b with h | h | h
  · left
    calc 2 * 2 ^ a = 2 ^ (a + 1) := by ring
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
  · right; left; rw [h]
  · right; right
    calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h

/-- The interleaving map: on the block `[2 M, 4 M)` it sends `2 M + j` to `2 M + 2 j` and
`3 M + j` to `2 M + 2 j + 1`. -/
def fwd (n : ℕ) : ℕ :=
  if n < 2 then n
  else if n < 3 * halfBlock n then 2 * n - 2 * halfBlock n else 2 * n + 1 - 4 * halfBlock n

/-- The inverse of `fwd`: on the block `[2 M, 4 M)` it sends the even numbers onto the first half
and the odd numbers onto the second half. -/
def bwd (m : ℕ) : ℕ :=
  if m < 2 then m
  else if m % 2 = 0 then m / 2 + halfBlock m else m / 2 + 2 * halfBlock m

theorem fwd_eq {n : ℕ} (hn : 2 ≤ n) :
    fwd n = if n < 3 * halfBlock n then 2 * n - 2 * halfBlock n
      else 2 * n + 1 - 4 * halfBlock n := by
  simp [fwd, show ¬ n < 2 by omega]

theorem bwd_eq {m : ℕ} (hm : 2 ≤ m) :
    bwd m = if m % 2 = 0 then m / 2 + halfBlock m else m / 2 + 2 * halfBlock m := by
  simp [bwd, show ¬ m < 2 by omega]

theorem fwd_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 * halfBlock n ≤ fwd n ∧ fwd n < 4 * halfBlock n := by
  have h := halfBlock_bounds hn
  rw [fwd_eq hn]
  split_ifs <;> omega

theorem bwd_bounds {m : ℕ} (hm : 2 ≤ m) :
    2 * halfBlock m ≤ bwd m ∧ bwd m < 4 * halfBlock m := by
  have h := halfBlock_bounds hm
  rw [bwd_eq hm]
  split_ifs <;> omega

theorem bwd_fwd (n : ℕ) : bwd (fwd n) = n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · simp [fwd, bwd, h]
  · have hM := halfBlock_bounds h
    have hf := fwd_bounds h
    have hpos := halfBlock_pos n
    have e := halfBlock_eq_of hf.1 hf.2
    rw [bwd_eq (by omega), e]
    rw [fwd_eq h] at hf ⊢
    split_ifs at hf ⊢ <;> omega

theorem fwd_bwd (m : ℕ) : fwd (bwd m) = m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · simp [fwd, bwd, h]
  · have hM := halfBlock_bounds h
    have hf := bwd_bounds h
    have hpos := halfBlock_pos m
    have e := halfBlock_eq_of hf.1 hf.2
    rw [fwd_eq (by omega), e]
    rw [bwd_eq h] at hf ⊢
    split_ifs at hf ⊢ <;> omega

/-- Coquet's permutation [Co86, IV.1], in the direction that preserves densities. -/
def perm : Equiv.Perm ℕ := ⟨fwd, bwd, bwd_fwd, fwd_bwd⟩

theorem perm_apply (n : ℕ) : perm n = fwd n := rfl

theorem perm_inv_apply (n : ℕ) : perm⁻¹ n = bwd n := rfl

theorem fwd_lt_of_lt {n x : ℕ} (hx : x < 2 * halfBlock n) : fwd x < 2 * halfBlock n := by
  rcases Nat.lt_or_ge x 2 with h | h
  · simpa [fwd, h] using hx
  · have h1 := halfBlock_bounds h
    have h2 := fwd_bounds h
    rcases halfBlock_tri x n with t | t | t <;> omega

theorem le_fwd_of_le {n x : ℕ} (hx : 4 * halfBlock n ≤ x) : 4 * halfBlock n ≤ fwd x := by
  have hpos := halfBlock_pos n
  have h : 2 ≤ x := by omega
  have h1 := halfBlock_bounds h
  have h2 := fwd_bounds h
  rcases halfBlock_tri x n with t | t | t <;> omega

/- ### The inverse satisfies Coquet's condition -/

theorem coquetCondition_inv : CoquetCondition perm⁻¹ := by
  refine ⟨1 / 4, by norm_num, fun α hα ↦ ?_⟩
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨k, hk⟩ : ∃ k : ℕ, max (max a 4) ⌈1 / α⌉₊ < 2 ^ k := ⟨_, Nat.lt_two_pow_self⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ k := ⟨_, rfl⟩
  rw [← hM] at hk
  have hbM : ∀ x, 2 * M ≤ x → x < 4 * M → halfBlock x = M := fun x h1 h2 ↦ by
    rw [hM] at h1 h2 ⊢; exact halfBlock_eq h1 h2
  have ha : a < M := by omega
  have h4 : 4 < M := by omega
  have hαM : 1 ≤ α * M := by
    have h1 : 1 / α ≤ (⌈1 / α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈1 / α⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast (show ⌈1 / α⌉₊ ≤ M by omega)
    have h3 : 1 / α ≤ (M : ℝ) := h1.trans h2
    rw [div_le_iff₀ hα] at h3
    linarith
  refine ⟨3 * M, by omega, (Finset.range (M - 1)).image (fun j ↦ 2 * M + 2 * j + 1),
    fun p ↦ p - 1, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun x y h ↦ by
      have h' : 2 * M + 2 * x + 1 = 2 * M + 2 * y + 1 := h
      omega), Finset.card_range]
    have h4' : ((3 * M : ℕ) : ℝ) ≤ 4 * ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * M ≤ 4 * (M - 1) by omega)
    linarith
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    have h' : 2 * M + 2 * i + 1 - 1 = 2 * M + 2 * j + 1 - 1 := hxy
    omega
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [Finset.mem_range] at hj
    refine ⟨?_, ⟨0, by omega, ?_⟩, ⟨2 * M + 2 * j + 2, by omega, ?_⟩, ?_, ?_⟩
    · rw [perm_inv_apply, bwd_eq (by omega), hbM _ (by omega) (by omega)]
      split_ifs <;> omega
    · have : bwd 0 = 0 := by simp [bwd]
      rw [perm_inv_apply, this]
      omega
    · rw [perm_inv_apply, bwd_eq (by omega), hbM _ (by omega) (by omega)]
      split_ifs <;> omega
    · show perm⁻¹ (2 * M + 2 * j + 1 - 1) < 3 * M
      rw [perm_inv_apply, bwd_eq (by omega), hbM _ (by omega) (by omega)]
      split_ifs <;> omega
    · show |((2 * M + 2 * j + 1 : ℕ) : ℝ) - ((2 * M + 2 * j + 1 - 1 : ℕ) : ℝ)| ≤
        α * ((2 * M + 2 * j + 1 : ℕ) : ℝ)
      rw [show 2 * M + 2 * j + 1 - 1 = 2 * M + 2 * j by omega]
      push_cast
      rw [show (2 * (M : ℝ) + 2 * j + 1 - (2 * M + 2 * j)) = 1 by ring, abs_one]
      have hj0 : (0 : ℝ) ≤ α * j := mul_nonneg hα.le (Nat.cast_nonneg j)
      nlinarith

/- ### The interleaving permutation does not satisfy Coquet's condition -/

/-- If `N` lies in the block `[2 M, 4 M)`, `p` lies outside `{n | fwd n < N}` and below one of its
points, and `q` is a point of this set within `T` of `p`, then `p` lies in one of three intervals
of length `T`. -/
theorem mem_three {N p q b T : ℕ} (hN : 2 ≤ N) (h1 : N ≤ fwd p) (hb1 : p ≤ b)
    (hb2 : fwd b < N) (h4 : fwd q < N) (hpq : p ≤ q + T) (hqp : q ≤ p + T) :
    p ∈ Ico ((N + 2 * halfBlock N + 1) / 2) ((N + 2 * halfBlock N + 1) / 2 + T) ∪
      Ico (3 * halfBlock N - T) (3 * halfBlock N) ∪
      Ico ((N + 4 * halfBlock N) / 2) ((N + 4 * halfBlock N) / 2 + T) := by
  have hM := halfBlock_bounds hN
  have hpos := halfBlock_pos N
  have hp2 : 2 * halfBlock N ≤ p := by
    by_contra h
    have := fwd_lt_of_lt (not_le.mp h)
    omega
  have hb4 : b < 4 * halfBlock N := by
    by_contra h
    have := le_fwd_of_le (not_lt.mp h)
    omega
  have hq4 : q < 4 * halfBlock N := by
    by_contra h
    have := le_fwd_of_le (not_lt.mp h)
    omega
  have hp4 : p < 4 * halfBlock N := by omega
  have ep : halfBlock p = halfBlock N := halfBlock_eq_of hp2 hp4
  have fp := fwd_eq (show 2 ≤ p by omega)
  rw [ep] at fp
  simp only [Finset.mem_union, Finset.mem_Ico]
  rcases Nat.lt_or_ge q (2 * halfBlock N) with hq | hq
  · split_ifs at fp <;> omega
  · have eq' : halfBlock q = halfBlock N := halfBlock_eq_of hq hq4
    have fq := fwd_eq (show 2 ≤ q by omega)
    rw [eq'] at fq
    split_ifs at fp fq <;> omega

theorem not_coquetCondition_perm : ¬ CoquetCondition perm := by
  rintro ⟨β, hβ, h⟩
  have hα : 0 < β / 24 := by positivity
  obtain ⟨N, hN, P, φ, hcard, -, hP⟩ := (Filter.frequently_atTop.mp (h (β / 24) hα)) 2
  have hN2 : 2 ≤ N := hN
  have hM := halfBlock_bounds hN2
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌊β / 24 * (4 * (halfBlock N : ℝ))⌋₊ := ⟨_, rfl⟩
  have hfl : β / 24 * (4 * (halfBlock N : ℝ)) < T + 1 := by
    rw [hT]; exact Nat.lt_floor_add_one _
  have hTle : (T : ℝ) ≤ β / 24 * (4 * (halfBlock N : ℝ)) := by
    rw [hT]; exact Nat.floor_le (by positivity)
  have hsub : P ⊆ Ico ((N + 2 * halfBlock N + 1) / 2) ((N + 2 * halfBlock N + 1) / 2 + T) ∪
      Ico (3 * halfBlock N - T) (3 * halfBlock N) ∪
      Ico ((N + 4 * halfBlock N) / 2) ((N + 4 * halfBlock N) / 2 + T) := by
    intro p hp
    obtain ⟨h1, -, ⟨b, hb1, hb2⟩, h4, h5⟩ := hP p hp
    rw [perm_apply] at h1 hb2 h4
    have hb4 : b < 4 * halfBlock N := by
      by_contra hh
      have := le_fwd_of_le (not_lt.mp hh)
      omega
    have hpR : (p : ℝ) ≤ 4 * (halfBlock N : ℝ) := by
      exact_mod_cast (show p ≤ 4 * halfBlock N by omega)
    have ht : β / 24 * (p : ℝ) ≤ β / 24 * (4 * (halfBlock N : ℝ)) := by gcongr
    rw [abs_le] at h5
    have hpq : p ≤ φ p + T := by
      by_contra hh
      have : (φ p : ℝ) + T + 1 ≤ p := by exact_mod_cast (show φ p + T + 1 ≤ p by omega)
      linarith
    have hqp : φ p ≤ p + T := by
      by_contra hh
      have : (p : ℝ) + T + 1 ≤ φ p := by exact_mod_cast (show p + T + 1 ≤ φ p by omega)
      linarith
    exact mem_three hN2 h1 hb1 hb2 h4 hpq hqp
  have hc3 : P.card ≤ 3 * T := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have h12 := Finset.card_union_le
      (Ico ((N + 2 * halfBlock N + 1) / 2) ((N + 2 * halfBlock N + 1) / 2 + T))
      (Ico (3 * halfBlock N - T) (3 * halfBlock N))
    simp only [Nat.card_Ico] at h12 ⊢
    omega
  have hc3' : (P.card : ℝ) ≤ 3 * T := by exact_mod_cast hc3
  have hMN : β * (2 * (halfBlock N : ℝ)) ≤ β * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hM.1) hβ.le
  have hNpos : 0 < β * N := mul_pos hβ (by exact_mod_cast (show 0 < N by omega))
  nlinarith

/-- The permutations with the property of Problem 71 do not form a group [Co86, IV.1]. -/
theorem not_group : type_of% @scottish_book_71.variants.not_group :=
  ⟨perm, (preservesDensity_iff perm).mpr not_coquetCondition_perm,
    coquet perm⁻¹ coquetCondition_inv⟩

end Funktor.Open.P71
