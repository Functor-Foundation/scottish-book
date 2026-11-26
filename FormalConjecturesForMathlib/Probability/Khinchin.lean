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

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Bitwise

/-!
# A Khinchin-type inequality for sums of signs

For `p < 2ʳ` let `sgn p j = (-1)^(bit j of p)`, so that `p ↦ (sgn p j)_{j<r}` runs over all sign
vectors. For real `a`, with `S(p) = Σ_{j<r} sgn p j * a j`:

* `Khinchin.sum_ssum_sq`: `Σ_p S(p)² = 2ʳ Σ_j a_j²`;
* `Khinchin.sum_ssum_pow_four_le`: `Σ_p S(p)⁴ ≤ 3 · 2ʳ (Σ_j a_j²)²`;
* `Finset.sum_sq_pow_three_le`: `(Σ f²)³ ≤ (Σ |f|)² Σ f⁴` for any finite family (interpolation of
  moments, via the Cauchy–Schwarz bounds `Finset.sq_sum_sq_le_sum_abs_mul_sum_abs_pow_three` and
  `Finset.sq_sum_abs_pow_three_le_sum_sq_mul_sum_pow_four`, chained by
  `pow_three_le_sq_mul_of_sq_le_mul_of_sq_le_mul`);
* `Khinchin.four_pow_mul_sum_sq_le`: `4ʳ Σ_j a_j² ≤ 3 (Σ_p |S(p)|)²`, i.e. the average of `|S|` is
  at least `‖a‖₂ / √3` (Khinchin's inequality for `p = 1` with constant `1/√3`, by the second and
  fourth moments);
* `Khinchin.four_pow_mul_sq_sum_abs_le`: `4ʳ (Σ_j |a_j|)² ≤ 3 r (Σ_p |S(p)|)²`.

Used for Problem 6 of the Scottish Book.
-/

@[expose] public section

open Finset

namespace Khinchin

/-- The sign `(-1)^(bit j of p)`. -/
def sgn (p j : ℕ) : ℝ := if p.testBit j then -1 else 1

lemma sgn_sq (p j : ℕ) : sgn p j ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num

lemma abs_sgn (p j : ℕ) : |sgn p j| = 1 := by unfold sgn; split_ifs <;> norm_num

/-- The signed sum `S_r(p) = Σ_{j<r} sgn p j * a j`. -/
def ssum (a : ℕ → ℝ) (r p : ℕ) : ℝ := ∑ j ∈ range r, sgn p j * a j

lemma ssum_low (a : ℕ → ℝ) (r p : ℕ) (hp : p < 2 ^ r) :
    ssum a (r + 1) p = ssum a r p + a r := by
  rw [ssum, sum_range_succ, ← ssum]
  simp [sgn, Nat.testBit_eq_false_of_lt hp]

lemma ssum_high (a : ℕ → ℝ) (r p : ℕ) (hp : p < 2 ^ r) :
    ssum a (r + 1) (2 ^ r + p) = ssum a r p - a r := by
  rw [ssum, sum_range_succ]
  have h1 : ∑ j ∈ range r, sgn (2 ^ r + p) j * a j = ssum a r p := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sgn, sgn, Nat.testBit_two_pow_add_gt (mem_range.1 hj)]
  rw [h1]
  simp [sgn, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hp]
  ring

lemma sum_range_two_pow_succ (f : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ range (2 ^ (r + 1)), f p = ∑ p ∈ range (2 ^ r), (f p + f (2 ^ r + p)) := by
  rw [pow_succ, mul_two, sum_range_add, sum_add_distrib]

/-- Second moment. -/
lemma sum_ssum_sq (a : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ range (2 ^ r), ssum a r p ^ 2 = 2 ^ r * ∑ j ∈ range r, a j ^ 2 := by
  induction r with
  | zero => simp [ssum]
  | succ r ih =>
    rw [sum_range_two_pow_succ]
    have : ∀ p ∈ range (2 ^ r), ssum a (r + 1) p ^ 2 + ssum a (r + 1) (2 ^ r + p) ^ 2 =
        2 * ssum a r p ^ 2 + 2 * a r ^ 2 := by
      intro p hp
      rw [ssum_low a r p (mem_range.1 hp), ssum_high a r p (mem_range.1 hp)]; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ih, sum_const, card_range, sum_range_succ]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- Fourth moment bound. -/
lemma sum_ssum_pow_four_le (a : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ range (2 ^ r), ssum a r p ^ 4 ≤ 3 * 2 ^ r * (∑ j ∈ range r, a j ^ 2) ^ 2 := by
  induction r with
  | zero => simp [ssum]
  | succ r ih =>
    rw [sum_range_two_pow_succ]
    have : ∀ p ∈ range (2 ^ r), ssum a (r + 1) p ^ 4 + ssum a (r + 1) (2 ^ r + p) ^ 4 =
        2 * ssum a r p ^ 4 + 12 * a r ^ 2 * ssum a r p ^ 2 + 2 * a r ^ 4 := by
      intro p hp
      rw [ssum_low a r p (mem_range.1 hp), ssum_high a r p (mem_range.1 hp)]; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_ssum_sq, sum_const, card_range, sum_range_succ]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    set Q := ∑ j ∈ range r, a j ^ 2
    have key : 0 ≤ 2 ^ r * a r ^ 4 := by positivity
    rw [pow_succ (2 : ℝ) r]
    nlinarith [ih, key]

/- ### Interpolation of moments -/

/-- **Cauchy–Schwarz** for the second moment: `(Σ f²)² ≤ Σ |f| · Σ |f|³`. -/
theorem _root_.Finset.sq_sum_sq_le_sum_abs_mul_sum_abs_pow_three {R ι : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (∑ i ∈ s, |f i|) * ∑ i ∈ s, |f i| ^ 3 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ by positivity)
    fun i _ ↦ le_of_eq <| by rw [← sq_abs (f i)]; ring

/-- **Cauchy–Schwarz** for the third absolute moment: `(Σ |f|³)² ≤ Σ f² · Σ f⁴`. -/
theorem _root_.Finset.sq_sum_abs_pow_three_le_sum_sq_mul_sum_pow_four {R ι : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, |f i| ^ 3) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, f i ^ 4 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity)
    fun i _ ↦ le_of_eq <| by rw [show f i ^ 4 = (f i ^ 2) ^ 2 by ring, ← sq_abs (f i)]; ring

/-- Chaining two quadratic bounds: if `b² ≤ a e`, `e² ≤ b c` and `0 ≤ c`, then `b³ ≤ a² c`. -/
theorem _root_.pow_three_le_sq_mul_of_sq_le_mul_of_sq_le_mul {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {a b c e : R} (hc : 0 ≤ c) (h1 : b ^ 2 ≤ a * e)
    (h2 : e ^ 2 ≤ b * c) : b ^ 3 ≤ a ^ 2 * c := by
  rcases le_or_gt b 0 with hb | hb
  · exact ((Odd.pow_nonpos_iff (by decide)).2 hb).trans (by positivity)
  refine le_of_mul_le_mul_left ?_ hb
  calc b * b ^ 3 = (b ^ 2) ^ 2 := by ring
    _ ≤ (a * e) ^ 2 := pow_le_pow_left₀ (sq_nonneg b) h1 2
    _ = a ^ 2 * e ^ 2 := by ring
    _ ≤ a ^ 2 * (b * c) := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    _ = b * (a ^ 2 * c) := by ring

/-- **Interpolation of moments**: `(Σ f²)³ ≤ (Σ |f|)² Σ f⁴`, by Cauchy–Schwarz twice:
`(Σ f²)² ≤ Σ |f| · Σ |f|³` and `(Σ |f|³)² ≤ Σ f² · Σ f⁴`. -/
theorem _root_.Finset.sum_sq_pow_three_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i ^ 2) ^ 3 ≤ (∑ i ∈ s, |f i|) ^ 2 * ∑ i ∈ s, f i ^ 4 :=
  pow_three_le_sq_mul_of_sq_le_mul_of_sq_le_mul (sum_nonneg fun _ _ ↦ by positivity)
    (s.sq_sum_sq_le_sum_abs_mul_sum_abs_pow_three f)
    (s.sq_sum_abs_pow_three_le_sum_sq_mul_sum_pow_four f)

/- ### Khinchin's inequality -/

/-- **Khinchin-type inequality** (constant `1/√3`), in squared form:
`4ʳ Σ_{j<r} a_j² ≤ 3 (Σ_{p<2ʳ} |S_r(p)|)²`. -/
theorem four_pow_mul_sum_sq_le (a : ℕ → ℝ) (r : ℕ) :
    4 ^ r * ∑ j ∈ range r, a j ^ 2 ≤ 3 * (∑ p ∈ range (2 ^ r), |ssum a r p|) ^ 2 := by
  set A := ∑ p ∈ range (2 ^ r), |ssum a r p|
  set Q := ∑ j ∈ range r, a j ^ 2
  have hB : ∑ p ∈ range (2 ^ r), ssum a r p ^ 2 = 2 ^ r * Q := sum_ssum_sq a r
  have hC : ∑ p ∈ range (2 ^ r), ssum a r p ^ 4 ≤ 3 * 2 ^ r * Q ^ 2 := sum_ssum_pow_four_le a r
  have h5 : (2 ^ r * Q) ^ 3 ≤ A ^ 2 * (3 * 2 ^ r * Q ^ 2) := by
    rw [← hB]
    exact (sum_sq_pow_three_le _ _).trans (by gcongr)
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hQ.eq_or_lt with hQ0 | hQpos
  · rw [← hQ0, mul_zero]; positivity
  have h6 : (4 : ℝ) ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  have h7 : (2 ^ r * Q ^ 2) * (4 ^ r * Q) ≤ (2 ^ r * Q ^ 2) * (3 * A ^ 2) := by
    rw [h6]; nlinarith [h5]
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- The ℓ¹ form: `4ʳ (Σ_{j<r} |a_j|)² ≤ 3 r (Σ_p |S_r(p)|)²`. -/
theorem four_pow_mul_sq_sum_abs_le (a : ℕ → ℝ) (r : ℕ) :
    4 ^ r * (∑ j ∈ range r, |a j|) ^ 2 ≤ 3 * r * (∑ p ∈ range (2 ^ r), |ssum a r p|) ^ 2 := by
  have h1 : (∑ j ∈ range r, |a j|) ^ 2 ≤ r * ∑ j ∈ range r, a j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range r) (f := fun j ↦ |a j|)
    simpa [sq_abs] using this
  calc 4 ^ r * (∑ j ∈ range r, |a j|) ^ 2 ≤ 4 ^ r * (r * ∑ j ∈ range r, a j ^ 2) := by gcongr
    _ = r * (4 ^ r * ∑ j ∈ range r, a j ^ 2) := by ring
    _ ≤ r * (3 * (∑ p ∈ range (2 ^ r), |ssum a r p|) ^ 2) :=
        mul_le_mul_of_nonneg_left (four_pow_mul_sum_sq_le a r) (Nat.cast_nonneg r)
    _ = 3 * r * (∑ p ∈ range (2 ^ r), |ssum a r p|) ^ 2 := by ring

end Khinchin
