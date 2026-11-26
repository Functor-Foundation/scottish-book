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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Hankel forms and the discrete Fourier transform

Let `ω` be a primitive `L`-th root of unity in `ℂ`. We prove orthogonality of the powers of `ω`,
the discrete Parseval identity and, as the main result, a bound for Hankel forms: if `M + M ≤ L`
and the trigonometric polynomial `A_t = ∑_{s<L} a_s ω^{t(L-s)}` satisfies `‖A_t‖ ≤ B` for all
`t < L`, then `|∑_{m,n<M} a(m+n) u_m v_n| ≤ B ‖u‖₂ ‖v‖₂`. This is the finite version of the
classical bound of a Hankel operator by the supremum norm of its symbol (Nehari's theorem in the
easy direction).

## Main results

* `IsPrimitiveRoot.sum_pow_mul_eq_ite`: `∑_{t<L} ω^{tj}` is `L` or `0` according as `L ∣ j`.
* `IsPrimitiveRoot.mul_conj_sum_mul_pow`: an exponential sum times its conjugate as a double sum.
* `IsPrimitiveRoot.sum_sum_mul_pow_sub_add_of_le`: orthogonality over a range `[0, M)`, `M ≤ L`.
* `IsPrimitiveRoot.sum_sum_sum_mul_pow_sub_add`: summing over `t < L` keeps the diagonal.
* `IsPrimitiveRoot.sum_norm_dft_sq`: discrete Parseval for sequences supported on `[0, M)`, `M ≤ L`.
* `IsPrimitiveRoot.sum_sum_mul_pow_sub_add`: `∑_{t,s<L} c_s ω^{t(L-s+j)} = L c_j` for `j < L`.
* `Finset.sum_mul_pow_mul_sum_mul_pow_mul_sum_mul_pow`: a product of three exponential sums as a
  triple sum.
* `IsPrimitiveRoot.sum_dft_mul_eq_hankel`: `∑_t A_t U_t V_t = L ∑_{m,n<M} a(m+n) u_m v_n`.
* `IsPrimitiveRoot.sqrt_sum_norm_dft_sq`: the square root of discrete Parseval.
* `Finset.norm_sum_mul_mul_le`: `‖∑_t A_t U_t V_t‖ ≤ B ‖U‖₂ ‖V‖₂` when `‖A_t‖ ≤ B`.
* `IsPrimitiveRoot.abs_hankel_le`: the Hankel form bound.
-/

@[expose] public section

/- ### A Cauchy–Schwarz bound for trilinear sums -/

/-- If `‖A t‖ ≤ B` on `s`, then `‖∑_{t ∈ s} A t U t V t‖ ≤ B ‖U‖₂ ‖V‖₂` (the triangle inequality
followed by the Cauchy–Schwarz inequality). -/
lemma Finset.norm_sum_mul_mul_le {ι : Type*} {s : Finset ι} {A : ι → ℂ} {B : ℝ}
    (hB : ∀ t ∈ s, ‖A t‖ ≤ B) (U V : ι → ℂ) :
    ‖∑ t ∈ s, A t * U t * V t‖ ≤
      B * √(∑ t ∈ s, ‖U t‖ ^ 2) * √(∑ t ∈ s, ‖V t‖ ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t₀ ht₀)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t ∈ s, ‖A t * U t * V t‖ ≤ ∑ t ∈ s, B * (‖U t‖ * ‖V t‖) :=
        sum_le_sum fun t ht ↦ by
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hB t ht) (by positivity)
    _ ≤ B * (√(∑ t ∈ s, ‖U t‖ ^ 2) * √(∑ t ∈ s, ‖V t‖ ^ 2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hB0
    _ = _ := (mul_assoc _ _ _).symm

namespace IsPrimitiveRoot

open Finset Complex

variable {L : ℕ} {ω : ℂ}

lemma sum_pow_mul_eq_ite (hω : IsPrimitiveRoot ω L) (j : ℕ) :
    ∑ t ∈ range L, ω ^ (t * j) = if L ∣ j then (L : ℂ) else 0 := by
  have e : ∀ t, ω ^ (t * j) = (ω ^ j) ^ t := fun t ↦ by rw [← pow_mul, mul_comm]
  simp_rw [e]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd j).2 h]; simp
  · have h1 : ω ^ j ≠ 1 := fun e ↦ h ((hω.pow_eq_one_iff_dvd j).1 e)
    have h2 : (ω ^ j) ^ L = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

private lemma dvd_sub_add_iff {s m : ℕ} (hs : s < L) (hm : m < L) : L ∣ (L - s + m) ↔ m = s := by
  constructor
  · rintro ⟨k, hk⟩
    have hk2 : k < 2 := by
      by_contra h
      have : L * 2 ≤ L * k := Nat.mul_le_mul_left L (by omega)
      omega
    interval_cases k <;> omega
  · rintro rfl; exact ⟨1, by omega⟩

lemma sum_pow_mul_sub_add (hω : IsPrimitiveRoot ω L) {s m : ℕ} (hs : s < L) (hm : m < L) :
    ∑ t ∈ range L, ω ^ (t * (L - s + m)) = if m = s then (L : ℂ) else 0 := by
  rw [sum_pow_mul_eq_ite hω]; exact if_congr (dvd_sub_add_iff hs hm) rfl rfl

lemma conj_pow_mul (hω : IsPrimitiveRoot ω L) (hL : L ≠ 0) (t : ℕ) {m : ℕ} (hm : m ≤ L) :
    (starRingEnd ℂ) (ω ^ (t * m)) = ω ^ (t * (L - m)) := by
  have hn : ‖ω ^ (t * m)‖ = 1 := by rw [norm_pow, hω.norm'_eq_one hL, one_pow]
  rw [← Complex.inv_eq_conj hn]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← pow_add, ← mul_add, Nat.sub_add_cancel hm, mul_comm, pow_mul, hω.pow_eq_one, one_pow]

/-- A finite exponential sum times its conjugate, expanded as a double sum: for `M ≤ L`,
`(∑_m c_m ω^{tm}) · conj (∑_m c_m ω^{tm}) = ∑_{m,m'} c_m conj(c_{m'}) ω^{t(L-m'+m)}`. -/
lemma mul_conj_sum_mul_pow (hω : IsPrimitiveRoot ω L) (hL : L ≠ 0) {M : ℕ} (hM : M ≤ L)
    (t : ℕ) (c : ℕ → ℂ) :
    (∑ m ∈ range M, c m * ω ^ (t * m)) * (starRingEnd ℂ) (∑ m ∈ range M, c m * ω ^ (t * m)) =
      ∑ m ∈ range M, ∑ m' ∈ range M,
        c m * (starRingEnd ℂ) (c m') * ω ^ (t * (L - m' + m)) := by
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun m' hm' ↦ ?_
  rw [map_mul, conj_pow_mul hω hL t (by have := mem_range.1 hm'; omega), mul_add, pow_add]
  ring

/-- Orthogonality of the powers of `ω` on a shorter range: for `M ≤ L` and `j < M`,
`∑_{t<L} ∑_{s<M} c_s ω^{t(L-s+j)} = L c_j`. -/
lemma sum_sum_mul_pow_sub_add_of_le (hω : IsPrimitiveRoot ω L) {M j : ℕ} (hM : M ≤ L)
    (hj : j ∈ range M) (c : ℕ → ℂ) :
    ∑ t ∈ range L, ∑ s ∈ range M, c s * ω ^ (t * (L - s + j)) = L * c j := by
  have hjL : j < L := by have := mem_range.1 hj; omega
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single j]
  · rw [sum_pow_mul_sub_add hω hjL hjL, if_pos rfl, mul_comm]
  · intro s hs hne
    rw [sum_pow_mul_sub_add hω (by have := mem_range.1 hs; omega) hjL, if_neg (Ne.symm hne),
      mul_zero]
  · intro h; exact absurd hj h

/-- Summing a double sum against `ω^{t(L-m'+m)}` over `t < L` keeps only its diagonal: for
`M ≤ L`, `∑_{t<L} ∑_{m,m'<M} d_{m,m'} ω^{t(L-m'+m)} = L ∑_{m<M} d_{m,m}`. -/
lemma sum_sum_sum_mul_pow_sub_add (hω : IsPrimitiveRoot ω L) {M : ℕ} (hM : M ≤ L)
    (d : ℕ → ℕ → ℂ) :
    ∑ t ∈ range L, ∑ m ∈ range M, ∑ m' ∈ range M, d m m' * ω ^ (t * (L - m' + m)) =
      L * ∑ m ∈ range M, d m m := by
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun m hm ↦ sum_sum_mul_pow_sub_add_of_le hω hM hm (d m)

/-- Discrete Parseval: `∑_t ‖∑_m u_m ω^{tm}‖² = L ∑_m u_m²` for `M ≤ L`. -/
lemma sum_norm_dft_sq (hω : IsPrimitiveRoot ω L) (hL : L ≠ 0) {M : ℕ} (hM : M ≤ L) (u : ℕ → ℝ) :
    ∑ t ∈ range L, ‖∑ m ∈ range M, (u m : ℂ) * ω ^ (t * m)‖ ^ 2 =
      L * ∑ m ∈ range M, u m ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', mul_conj_sum_mul_pow hω hL hM]
  rw [sum_sum_sum_mul_pow_sub_add hω hM]
  simp [sq]

/-- Orthogonality of the powers of `ω` picks out one coefficient: for `j < L`,
`∑_{t<L} ∑_{s<L} c_s ω^{t(L-s+j)} = L c_j`. -/
lemma sum_sum_mul_pow_sub_add (hω : IsPrimitiveRoot ω L) {j : ℕ} (hj : j < L) (c : ℕ → ℂ) :
    ∑ t ∈ range L, ∑ s ∈ range L, c s * ω ^ (t * (L - s + j)) = L * c j :=
  sum_sum_mul_pow_sub_add_of_le hω le_rfl (mem_range.2 hj) c

end IsPrimitiveRoot

/-- The product of three finite exponential sums in a commutative semiring, expanded as a triple
sum: `(∑_s a_s ω^{t(L-s)}) (∑_m u_m ω^{tm}) (∑_n v_n ω^{tn}) =
∑_{m,n,s} a_s u_m v_n ω^{t(L-s+(m+n))}`. -/
lemma Finset.sum_mul_pow_mul_sum_mul_pow_mul_sum_mul_pow {R : Type*} [CommSemiring R] (ω : R)
    (L M t : ℕ) (a u v : ℕ → R) :
    (∑ s ∈ range L, a s * ω ^ (t * (L - s))) * (∑ m ∈ range M, u m * ω ^ (t * m)) *
      (∑ n ∈ range M, v n * ω ^ (t * n)) =
      ∑ m ∈ range M, ∑ n ∈ range M, ∑ s ∈ range L,
        a s * u m * v n * ω ^ (t * (L - s + (m + n))) := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ sum_congr rfl fun s _ ↦ ?_
  simp only [mul_add, pow_add]
  ring

namespace IsPrimitiveRoot

open Finset Complex

variable {L : ℕ} {ω : ℂ}

/-- The Hankel form through the discrete Fourier transform:
`∑_t A_t U_t V_t = L ∑_{m,n<M} a(m+n) u_m v_n`. -/
lemma sum_dft_mul_eq_hankel (hω : IsPrimitiveRoot ω L) {M : ℕ} (hML : M + M ≤ L) (a u v : ℕ → ℝ) :
    ∑ t ∈ range L, (∑ s ∈ range L, (a s : ℂ) * ω ^ (t * (L - s))) *
      (∑ m ∈ range M, (u m : ℂ) * ω ^ (t * m)) * (∑ n ∈ range M, (v n : ℂ) * ω ^ (t * n)) =
      L * ((∑ m ∈ range M, ∑ n ∈ range M, a (m + n) * u m * v n : ℝ) : ℂ) := by
  simp_rw [sum_mul_pow_mul_sum_mul_pow_mul_sum_mul_pow]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hmn : m + n < L := by have := mem_range.1 hm; have := mem_range.1 hn; omega
  exact sum_sum_mul_pow_sub_add hω hmn fun s ↦ (a s : ℂ) * u m * v n

/-- The `ℓ²` norm of the discrete Fourier transform: the square root of the discrete Parseval
identity `sum_norm_dft_sq`. -/
lemma sqrt_sum_norm_dft_sq (hω : IsPrimitiveRoot ω L) (hL : L ≠ 0) {M : ℕ} (hM : M ≤ L)
    (u : ℕ → ℝ) :
    √(∑ t ∈ range L, ‖∑ m ∈ range M, (u m : ℂ) * ω ^ (t * m)‖ ^ 2) =
      √L * √(∑ m ∈ range M, u m ^ 2) := by
  rw [sum_norm_dft_sq hω hL hM u, Real.sqrt_mul (Nat.cast_nonneg L)]

/-- **Hankel forms via the discrete Fourier transform.** If `M + M ≤ L`, `ω` is a primitive
`L`-th root of unity and `‖∑_{s<L} a_s ω^{t(L-s)}‖ ≤ B` for all `t < L`, then
`|∑_{m,n<M} a(m+n) u_m v_n| ≤ B ‖u‖₂ ‖v‖₂`. -/
theorem abs_hankel_le (hω : IsPrimitiveRoot ω L) (hL : L ≠ 0) {M : ℕ} (hML : M + M ≤ L)
    (a u v : ℕ → ℝ) {B : ℝ}
    (hB : ∀ t ∈ range L, ‖∑ s ∈ range L, (a s : ℂ) * ω ^ (t * (L - s))‖ ≤ B) :
    |∑ m ∈ range M, ∑ n ∈ range M, a (m + n) * u m * v n| ≤
      B * √(∑ m ∈ range M, u m ^ 2) * √(∑ n ∈ range M, v n ^ 2) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hM : M ≤ L := by omega
  have h := Finset.norm_sum_mul_mul_le hB (fun t ↦ ∑ m ∈ range M, (u m : ℂ) * ω ^ (t * m))
    (fun t ↦ ∑ n ∈ range M, (v n : ℂ) * ω ^ (t * n))
  rw [sum_dft_mul_eq_hankel hω hML a u v, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, sqrt_sum_norm_dft_sq hω hL hM u, sqrt_sum_norm_dft_sq hω hL hM v] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hLpos
  conv_rhs => rw [← Real.mul_self_sqrt hLpos.le]
  ring

end IsPrimitiveRoot

end
