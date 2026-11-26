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
import FormalConjectures.ScottishBook.«8»
import Funktor.ScottishBook88

/-!
# Scottish Book Problem 8: proof (negative answer, Baire category on the Cantor set)

Write `T_c(N+1) = ∑_{M ≤ N} ∑_{n ≤ M} c_n`, so that `c` is Cesàro summable iff `T_c(N)/N`
converges. If `c = a * b` (Cauchy product), then `T_c(N+1) = ∑_{k ≤ N} A_k B_{N-k}` where `A`, `B`
are the partial sums of `a`, `b`; if the series converge, `A` and `B` are bounded.

We parametrize Cesàro summable sequences by the Cantor set `t : ℕ → Bool`: `T_{c(t)}(N+1) = w_t(N)`,
where `w_t` equals `48^j` times the Rudin–Shapiro block `blk j` of problem 88 on `[4^j, 2·4^j)` when
`t j = true`, and `0` otherwise; `|w_t(N)| ≤ (3/4)^j N`, so `w_t(N)/N → 0`.
If every such `c(t)` were a Cauchy product of convergent series, the closed sets
`F_n = {t | w_t = A * B with |A|, |B| ≤ n}` (closed by compactness of `[-n, n]^ℕ`) would cover the
Cantor set, so by Baire one of them contains a cylinder. Flipping a coordinate `J` outside the
cylinder's support, `48^J blk J` is a difference of two convolutions `A * B` with `|A|, |B| ≤ n`.
Pairing with `blk J`: the left side is `(3/4)^J`, while the Hankel bound of problem 88
(`block_bound`) bounds the right side by `4√2 n² (1/2)^J`; contradiction for large `J`.

Written independently, by duality with our proof of problem 88; the commentary in the 2015
edition reduces the problem to Hankel matrices, and Peller [Pe07] derives the answer from a theorem
of his 1982 paper on them. The Baire reduction is the standard one; we did not search the
literature for this exact argument.

Form (b) of the entry (`scottish_book_8.variants.b`) follows from (a): given convergent `x`, `y`
for the sequence `T_c(n+1)/(n+1)`, the differences `Δx`, `Δy` are convergent series whose Cauchy
product has the same iterated partial sums as `c`, hence equals `c`. (Argument and code of this
step from an independent reviewer session.)

The form with complex factors (`scottish_book_8.variants.complex_factors`, real `c`, complex `a`,
`b`) runs the same argument:
the sets `FC n` are closed by compactness of closed balls in `ℂ^ℕ`, and the pairing estimate
splits `y` into real and imaginary parts, each bounded by `block_bound`, which doubles the constant.
The counterexamples `c(t)` are the same real sequences. The complex form
(`scottish_book_8.variants.complex`) follows by viewing a real series as a complex one.
-/

namespace Funktor.ScottishBook8

open Finset Filter Topology Funktor.ScottishBook88

/- ### Algebra of iterated partial sums -/

/-- Iterated partial sums of a second difference. -/
lemma sum_sum_d2 (u : ℕ → ℝ) (h0 : u 0 = 0) (N : ℕ) :
    ∑ M ∈ range (N + 1), ∑ n ∈ range (M + 1), (u n - 2 * u (n - 1) + u (n - 2)) = u N := by
  have h1 : ∀ M, ∑ n ∈ range (M + 1), (u n - 2 * u (n - 1) + u (n - 2)) = u M - u (M - 1) := by
    intro M
    induction M with
    | zero => simp [h0]
    | succ M ih =>
      rw [sum_range_succ, ih, show M + 1 - 1 = M by omega, show M + 1 - 2 = M - 1 by omega]
      ring
  simp_rw [h1]
  induction N with
  | zero => simp [h0]
  | succ N ih => rw [sum_range_succ, ih, show N + 1 - 1 = N by omega]; ring

open PowerSeries in
lemma coeff_mk_mul {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    coeff n (mk f * mk g) = ∑ k ∈ range (n + 1), f k * g (n - k) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i (mk f) * coeff j (mk g))]
  simp

open PowerSeries in
/-- Iterated partial sums of a Cauchy product: `T_{a*b}(N+1) = ∑_{k ≤ N} A_k B_{N-k}`. -/
lemma sum_sum_cauchy {R : Type*} [CommRing R] (a b c : ℕ → R)
    (h : ∀ n, c n = ∑ k ∈ range (n + 1), a k * b (n - k))
    (N : ℕ) :
    ∑ M ∈ range (N + 1), ∑ n ∈ range (M + 1), c n =
      ∑ k ∈ range (N + 1), (∑ i ∈ range (k + 1), a i) * ∑ i ∈ range (N - k + 1), b i := by
  have ps : ∀ f : ℕ → R, mk (fun n ↦ ∑ i ∈ range (n + 1), f i) = mk f * PowerSeries.mk 1 := by
    intro f; ext n; rw [coeff_mk_mul]; simp
  have hc : mk c = mk a * mk b := by ext n; rw [coeff_mk_mul, coeff_mk, h n]
  have e1 := coeff_mk_mul (fun n ↦ ∑ i ∈ range (n + 1), a i) (fun n ↦ ∑ i ∈ range (n + 1), b i) N
  rw [ps a, ps b] at e1
  rw [← e1]
  have e2 : ∑ M ∈ range (N + 1), ∑ n ∈ range (M + 1), c n =
      coeff N (mk (fun M ↦ ∑ n ∈ range (M + 1), c n) * PowerSeries.mk 1) := by rw [coeff_mk_mul]; simp
  rw [e2, ps c, hc]
  congr 1
  ring

/-- Pairing a symbol `d` vanishing from `L` on against a convolution, as a Hankel form. -/
lemma sum_mul_conv {R : Type*} [CommRing R] (L : ℕ) (d x y : ℕ → R) (hd : ∀ N, L ≤ N → d N = 0) :
    ∑ N ∈ range L, d N * ∑ k ∈ range (N + 1), x k * y (N - k) =
      ∑ k ∈ range L, x k * ∑ l ∈ range L, d (k + l) * y l := by
  have hflip := sum_range_diag_flip L (fun k l ↦ x k * (d (k + l) * y l))
  have e1 : ∑ N ∈ range L, d N * ∑ k ∈ range (N + 1), x k * y (N - k) =
      ∑ N ∈ range L, ∑ k ∈ range (N + 1), x k * (d (k + (N - k)) * y (N - k)) := by
    refine sum_congr rfl fun N _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [show k + (N - k) = N by simp at hk; omega]
    ring
  rw [e1, hflip]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← mul_sum]
  congr 1
  refine sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun l _ hl ↦ ?_
  rw [hd _ (by simp at hl; omega), zero_mul]

/- ### The family `w_t` -/

lemma log_eq_of_blk_ne_zero {j k : ℕ} (h : blk j k ≠ 0) : Nat.log 4 k = j := by
  have := mem_of_blk_ne_zero h
  exact Nat.log_eq_of_pow_le_of_lt_pow this.1 (by rw [pow_succ]; omega)

lemma abs_blk {j k : ℕ} (hk : 4 ^ j ≤ k ∧ k < 2 * 4 ^ j) : |blk j k| = (1 / 16 : ℝ) ^ j := by
  rw [blk, if_pos hk, abs_mul, (RudinShapiro.abs_coeffs _ _).1, mul_one,
    abs_of_nonneg (by positivity)]

/-- The block `48^j blk j` sitting at `N`, switched on by the coordinate `t j`, `j = log₄ N`. -/
noncomputable def w (t : ℕ → Bool) (N : ℕ) : ℝ :=
  if t (Nat.log 4 N) then (48 : ℝ) ^ Nat.log 4 N * blk (Nat.log 4 N) N else 0

lemma w_zero (t : ℕ → Bool) : w t 0 = 0 := by
  simp [w, blk_eq_zero_of_lt (j := 0) (k := 0) (by norm_num)]

lemma abs_w_le (t : ℕ → Bool) {j N : ℕ} (hN : 4 ^ j ≤ N) : |w t N| ≤ (3 / 4 : ℝ) ^ j * N := by
  unfold w
  split_ifs
  · set i := Nat.log 4 N
    by_cases hb : blk i N = 0
    · rw [hb, mul_zero, abs_zero]; positivity
    have hm := mem_of_blk_ne_zero hb
    rw [abs_mul, abs_blk hm, abs_of_nonneg (by positivity)]
    have hji : j ≤ i := by
      have : 4 ^ j < 4 ^ (i + 1) := by rw [pow_succ]; omega
      exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this)
    calc (48 : ℝ) ^ i * (1 / 16) ^ i = (3 / 4) ^ i * (4 : ℝ) ^ i := by
          rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (3 / 4) ^ j * N := by
          refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hji)
            (by exact_mod_cast hm.1) (by positivity) (by positivity)
  · rw [abs_zero]; positivity

lemma continuous_w (N : ℕ) : Continuous fun t : ℕ → Bool ↦ w t N := by
  unfold w
  exact (continuous_of_discreteTopology (f := fun b : Bool ↦
    if b then (48 : ℝ) ^ Nat.log 4 N * blk (Nat.log 4 N) N else 0)).comp (continuous_apply _)

/-- The Cesàro summable sequence with `T_{c(t)}(N+1) = w_t(N)`. -/
noncomputable def c (t : ℕ → Bool) (n : ℕ) : ℝ := w t n - 2 * w t (n - 1) + w t (n - 2)

lemma cesaro_c (t : ℕ → Bool) :
    Tendsto (fun N : ℕ ↦ (∑ M ∈ range N, ∑ n ∈ range (M + 1), c t n) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (show (3 / 4 : ℝ) < 1 by norm_num)
  refine ⟨4 ^ j + 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, (Nat.sub_add_cancel hN1).symm⟩
  have hPK : 4 ^ j ≤ K := Nat.le_of_succ_le_succ hN
  simp only [c]
  rw [sum_sum_d2 (w t) (w_zero t) K, Real.dist_eq, sub_zero, abs_div,
    abs_of_pos (show (0 : ℝ) < ((K + 1 : ℕ) : ℝ) by positivity), div_lt_iff₀ (by positivity)]
  calc |w t K| ≤ (3 / 4 : ℝ) ^ j * K := abs_w_le t hPK
    _ < ε * ((K + 1 : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
        nlinarith [pow_pos (show (0 : ℝ) < 3 / 4 by norm_num) j]

/- ### Closed sets of factorizations -/

/-- Parameters `t` for which `w_t` is a convolution of two sequences bounded by `n`. -/
def F (n : ℕ) : Set (ℕ → Bool) :=
  {t | ∃ x y : ℕ → ℝ, (∀ k, |x k| ≤ n) ∧ (∀ k, |y k| ≤ n) ∧
    ∀ N, w t N = ∑ k ∈ range (N + 1), x k * y (N - k)}

lemma isClosed_F (n : ℕ) : IsClosed (F n) := by
  set K : Set ((ℕ → Bool) × (ℕ → ℝ) × (ℕ → ℝ)) :=
    {p | (∀ k, |p.2.1 k| ≤ n) ∧ (∀ k, |p.2.2 k| ≤ n) ∧
      ∀ N, w p.1 N = ∑ k ∈ range (N + 1), p.2.1 k * p.2.2 (N - k)}
  have hKc : IsClosed K := by
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const).inter
      ((isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const).inter
        (isClosed_iInter fun N ↦ isClosed_eq ?_ ?_))
    all_goals first | fun_prop | exact (continuous_w _).comp continuous_fst
  have hsub : K ⊆ Set.univ ×ˢ (Set.univ.pi fun _ ↦ Set.Icc (-(n : ℝ)) n) ×ˢ
      (Set.univ.pi fun _ ↦ Set.Icc (-(n : ℝ)) n) := by
    rintro ⟨t, x, y⟩ ⟨hx, hy, -⟩
    exact ⟨trivial, fun k _ ↦ abs_le.1 (hx k), fun k _ ↦ abs_le.1 (hy k)⟩
  have hcpt : IsCompact K := (isCompact_univ.prod ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc))).of_isClosed_subset hKc hsub
  have hF : F n = Prod.fst '' K := by
    ext t
    constructor
    · rintro ⟨x, y, h⟩; exact ⟨(t, x, y), h, rfl⟩
    · rintro ⟨⟨t', x, y⟩, h, rfl⟩; exact ⟨x, y, h⟩
  rw [hF]
  exact (hcpt.image continuous_fst).isClosed

/- ### The pairing estimate -/

lemma sum_blk_sq (J : ℕ) :
    ∑ N ∈ range (2 * 4 ^ J), blk J N * blk J N = (4 : ℝ) ^ J * ((1 / 16) ^ J) ^ 2 := by
  rw [two_mul, sum_range_add]
  rw [sum_eq_zero fun N hN ↦ by rw [blk_eq_zero_of_lt (mem_range.1 hN), zero_mul], zero_add]
  rw [sum_congr rfl fun k hk ↦ show blk J (4 ^ J + k) * blk J (4 ^ J + k) = ((1 / 16 : ℝ) ^ J) ^ 2 by
    rw [← abs_mul_abs_self, abs_blk (by simp at hk; omega), sq]]
  simp

lemma abs_pairing_le (J n : ℕ) (x y : ℕ → ℝ) (hx : ∀ k, |x k| ≤ n) (hy : ∀ k, |y k| ≤ n) :
    |∑ N ∈ range (2 * 4 ^ J), blk J N * ∑ k ∈ range (N + 1), x k * y (N - k)| ≤
      n * (2 * √2 * n * (1 / 2) ^ J) := by
  rw [sum_mul_conv _ _ _ _ fun N hN ↦ blk_eq_zero_of_ge hN]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ range (2 * 4 ^ J), |x k * ∑ l ∈ range (2 * 4 ^ J), blk J (k + l) * y l|
      ≤ ∑ k ∈ range (2 * 4 ^ J), n * |∑ l ∈ range (2 * 4 ^ J), blk J (k + l) * y l| :=
        sum_le_sum fun k _ ↦ by rw [abs_mul]; gcongr; exact hx k
    _ = n * ∑ k ∈ range (2 * 4 ^ J), |∑ l ∈ range (2 * 4 ^ J), blk J (k + l) * y l| := by
        rw [mul_sum]
    _ ≤ n * (2 * √2 * n * (1 / 2) ^ J) := by gcongr; exact block_bound J _ _ y hy

/-- **Scottish Book Problem 8 (Mazur): negative answer.** -/
theorem scottish_book_8 : type_of% _root_.ScottishBook8.scottish_book_8 := by
  intro H
  -- every `t` lies in some `F n`
  have hcov : ⋃ n, F n = Set.univ := by
    refine Set.eq_univ_of_forall fun t ↦ ?_
    obtain ⟨a, b, ⟨α, ha⟩, ⟨β, hb⟩, hab⟩ := H (c t) ⟨0, cesaro_c t⟩
    have bdd : ∀ f : ℕ → ℝ, ∀ γ, Tendsto (fun N ↦ ∑ n ∈ range N, f n) atTop (𝓝 γ) →
        ∃ C, ∀ k, |∑ i ∈ range (k + 1), f i| ≤ C := by
      intro f γ hf
      obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1
        (Metric.isBounded_range_of_tendsto _ (hf.comp (tendsto_add_atTop_nat 1)))
      exact ⟨C, fun k ↦ hC _ ⟨k, rfl⟩⟩
    obtain ⟨CA, hCA⟩ := bdd a α ha
    obtain ⟨CB, hCB⟩ := bdd b β hb
    refine Set.mem_iUnion.2 ⟨⌈max CA CB⌉₊, fun k ↦ ∑ i ∈ range (k + 1), a i,
      fun k ↦ ∑ i ∈ range (k + 1), b i, fun k ↦ ?_, fun k ↦ ?_, fun N ↦ ?_⟩
    · beta_reduce; exact (hCA k).trans ((le_max_left _ _).trans (Nat.le_ceil _))
    · beta_reduce; exact (hCB k).trans ((le_max_right _ _).trans (Nat.le_ceil _))
    · rw [← sum_sum_cauchy a b (c t) hab N, ← sum_sum_d2 (w t) (w_zero t) N]
      rfl
  obtain ⟨n, t₀, ht₀⟩ := nonempty_interior_of_iUnion_of_closed isClosed_F hcov
  -- a cylinder around `t₀` lies in `F n`
  have hnhds : F n ∈ 𝓝 t₀ := mem_interior_iff_mem_nhds.1 ht₀
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, s, hs, hIs⟩ := hnhds
  -- choose `J` outside the support with `(3/2)^J > 4√2 n²`
  have hev : ∀ᶠ J : ℕ in atTop, 4 * √2 * (n : ℝ) ^ 2 < (3 / 2 : ℝ) ^ J :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_gt_atTop _
  obtain ⟨J, hJ, hJI⟩ := (hev.and (eventually_gt_atTop (I.sup id))).exists
  have hJnot : J ∉ I := fun h ↦ by
    have := le_sup (f := id) h; simp at this; omega
  have hmem : ∀ b : Bool, Function.update t₀ J b ∈ F n := fun b ↦ hIs fun i hi ↦ by
    rw [Function.update_of_ne (by rintro rfl; exact hJnot hi)]
    exact mem_of_mem_nhds (hs i)
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := hmem true
  obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := hmem false
  -- the difference of the two parameters is the block `48^J blk J`
  have hdiff : ∀ N, w (Function.update t₀ J true) N - w (Function.update t₀ J false) N =
      (48 : ℝ) ^ J * blk J N := by
    intro N
    by_cases hN : Nat.log 4 N = J
    · simp [w, hN]
    · have hb : blk J N = 0 := by
        by_contra hb; exact hN (log_eq_of_blk_ne_zero hb)
      simp [w, Function.update_of_ne hN, hb]
  set L := 2 * 4 ^ J
  have hP : ∑ N ∈ range L, blk J N * ((48 : ℝ) ^ J * blk J N) = (3 / 4 : ℝ) ^ J := by
    simp_rw [mul_left_comm (blk J _)]
    rw [← mul_sum, sum_blk_sq, ← pow_mul, show J * 2 = J + J by ring, pow_add, ← mul_pow,
      ← mul_pow, ← mul_pow]
    norm_num
  have hP' : ∑ N ∈ range L, blk J N * ((48 : ℝ) ^ J * blk J N) =
      ∑ N ∈ range L, blk J N * ∑ k ∈ range (N + 1), x₁ k * y₁ (N - k) -
        ∑ N ∈ range L, blk J N * ∑ k ∈ range (N + 1), x₂ k * y₂ (N - k) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun N _ ↦ ?_
    rw [← hdiff N, h₁ N, h₂ N]; ring
  have hle : (3 / 4 : ℝ) ^ J ≤ 2 * (n * (2 * √2 * n * (1 / 2) ^ J)) := by
    rw [← hP, hP']
    refine (abs_sub _ _).trans' (le_abs_self _) |>.trans ?_
    linarith [abs_pairing_le J n x₁ y₁ hx₁ hy₁, abs_pairing_le J n x₂ y₂ hx₂ hy₂]
  have h34 : (3 / 4 : ℝ) ^ J = (3 / 2) ^ J * (1 / 2) ^ J := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (1 / 2) ^ J := by positivity
  rw [h34] at hle
  nlinarith

/- ### Form (b) -/

/-- Two sequences with the same iterated partial sums are equal. -/
lemma eq_of_sum_sum_eq (f g : ℕ → ℝ)
    (h : ∀ N, ∑ M ∈ range (N + 1), ∑ m ∈ range (M + 1), f m =
      ∑ M ∈ range (N + 1), ∑ m ∈ range (M + 1), g m) : f = g := by
  have h1 : ∀ M, ∑ m ∈ range (M + 1), f m = ∑ m ∈ range (M + 1), g m := by
    intro M
    induction M with
    | zero => simpa using h 0
    | succ M _ =>
      have h2 := h (M + 1); have h3 := h M
      rw [sum_range_succ] at h2; rw [sum_range_succ (fun M ↦ ∑ m ∈ range (M + 1), g m)] at h2
      linarith
  funext n
  induction n with
  | zero => simpa using h1 0
  | succ n _ =>
    have h2 := h1 (n + 1); have h3 := h1 n
    rw [sum_range_succ, sum_range_succ g] at h2
    linarith

theorem scottish_book_8.variants.b :
    type_of% _root_.ScottishBook8.scottish_book_8.variants.b := by
  intro H
  apply scottish_book_8
  rintro c ⟨s, hs⟩
  set T : ℕ → ℝ := fun n ↦ ∑ M ∈ range (n + 1), ∑ m ∈ range (M + 1), c m
  have hz : Tendsto (fun n : ℕ ↦ T n / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    have := hs.comp (tendsto_add_atTop_nat 1)
    simpa [T, Function.comp_def] using this
  obtain ⟨x, y, ⟨X, hx⟩, ⟨Y, hy⟩, hxy⟩ := H _ ⟨s, hz⟩
  let d : (ℕ → ℝ) → ℕ → ℝ := fun f k ↦ if k = 0 then f 0 else f k - f (k - 1)
  have hd : ∀ f : ℕ → ℝ, ∀ k, ∑ i ∈ range (k + 1), d f i = f k := by
    intro f k
    induction k with
    | zero => simp [d]
    | succ k ih => rw [sum_range_succ, ih]; simp [d]
  have hconv : ∀ f : ℕ → ℝ, ∀ F, Tendsto f atTop (𝓝 F) →
      ∃ A, Tendsto (fun N ↦ ∑ n ∈ range N, d f n) atTop (𝓝 A) := by
    intro f F hf
    refine ⟨F, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
    simpa [hd] using hf
  refine ⟨d x, d y, hconv x X hx, hconv y Y hy, fun n ↦ ?_⟩
  have := eq_of_sum_sum_eq c (fun n ↦ ∑ k ∈ range (n + 1), d x k * d y (n - k)) (fun N ↦ by
    rw [sum_sum_cauchy (d x) (d y) _ (fun _ ↦ rfl) N]
    simp only [hd]
    have h := hxy N
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp at h
    linarith)
  exact congrFun this n

example : type_of% scottish_book_8.variants.b =
    type_of% _root_.ScottishBook8.scottish_book_8.variants.b := rfl

/- ### Complex factors -/

/-- Parameters `t` for which `w_t` is a convolution of two complex sequences bounded by `n`. -/
def FC (n : ℕ) : Set (ℕ → Bool) :=
  {t | ∃ x y : ℕ → ℂ, (∀ k, ‖x k‖ ≤ n) ∧ (∀ k, ‖y k‖ ≤ n) ∧
    ∀ N, (w t N : ℂ) = ∑ k ∈ range (N + 1), x k * y (N - k)}

lemma isClosed_FC (n : ℕ) : IsClosed (FC n) := by
  set K : Set ((ℕ → Bool) × (ℕ → ℂ) × (ℕ → ℂ)) :=
    {p | (∀ k, ‖p.2.1 k‖ ≤ n) ∧ (∀ k, ‖p.2.2 k‖ ≤ n) ∧
      ∀ N, (w p.1 N : ℂ) = ∑ k ∈ range (N + 1), p.2.1 k * p.2.2 (N - k)}
  have hKc : IsClosed K := by
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const).inter
      ((isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const).inter
        (isClosed_iInter fun N ↦ isClosed_eq ?_ ?_))
    all_goals first
      | fun_prop
      | exact Complex.continuous_ofReal.comp ((continuous_w _).comp continuous_fst)
  have hsub : K ⊆ Set.univ ×ˢ (Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) n) ×ˢ
      (Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) n) := by
    rintro ⟨t, x, y⟩ ⟨hx, hy, -⟩
    exact ⟨trivial, fun k _ ↦ mem_closedBall_zero_iff.2 (hx k),
      fun k _ ↦ mem_closedBall_zero_iff.2 (hy k)⟩
  have hcpt : IsCompact K :=
    (isCompact_univ.prod ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _))).of_isClosed_subset hKc hsub
  have hF : FC n = Prod.fst '' K := by
    ext t
    constructor
    · rintro ⟨x, y, h⟩; exact ⟨(t, x, y), h, rfl⟩
    · rintro ⟨⟨t', x, y⟩, h, rfl⟩; exact ⟨x, y, h⟩
  rw [hF]
  exact (hcpt.image continuous_fst).isClosed

/-- The pairing estimate for complex factors: real and imaginary parts separately. -/
lemma norm_pairing_le (J n : ℕ) (x y : ℕ → ℂ) (hx : ∀ k, ‖x k‖ ≤ n) (hy : ∀ k, ‖y k‖ ≤ n) :
    ‖∑ N ∈ range (2 * 4 ^ J), (blk J N : ℂ) * ∑ k ∈ range (N + 1), x k * y (N - k)‖ ≤
      n * (4 * √2 * n * (1 / 2) ^ J) := by
  rw [sum_mul_conv _ (fun N ↦ (blk J N : ℂ)) _ _ fun N hN ↦ by simp [blk_eq_zero_of_ge hN]]
  refine (norm_sum_le _ _).trans ?_
  set L := 2 * 4 ^ J
  have hinner : ∀ k, ‖∑ l ∈ range L, (blk J (k + l) : ℂ) * y l‖ ≤
      |∑ l ∈ range L, blk J (k + l) * (y l).re| + |∑ l ∈ range L, blk J (k + l) * (y l).im| := by
    intro k
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp [Complex.re_sum, Complex.im_sum]
  calc ∑ k ∈ range L, ‖x k * ∑ l ∈ range L, (blk J (k + l) : ℂ) * y l‖
      ≤ ∑ k ∈ range L, n * (|∑ l ∈ range L, blk J (k + l) * (y l).re| +
          |∑ l ∈ range L, blk J (k + l) * (y l).im|) :=
        sum_le_sum fun k _ ↦ by rw [norm_mul]; gcongr; exacts [hx k, hinner k]
    _ = n * (∑ k ∈ range L, |∑ l ∈ range L, blk J (k + l) * (y l).re| +
          ∑ k ∈ range L, |∑ l ∈ range L, blk J (k + l) * (y l).im|) := by
        rw [← sum_add_distrib, mul_sum]
    _ ≤ n * (2 * √2 * n * (1 / 2) ^ J + 2 * √2 * n * (1 / 2) ^ J) := by
        gcongr
        · exact block_bound J _ _ (fun l ↦ (y l).re) fun l ↦ (Complex.abs_re_le_norm _).trans (hy l)
        · exact block_bound J _ _ (fun l ↦ (y l).im) fun l ↦ (Complex.abs_im_le_norm _).trans (hy l)
    _ = n * (4 * √2 * n * (1 / 2) ^ J) := by ring

/-- **Scottish Book Problem 8 with complex factors: negative answer.** The real sequences `c(t)`
are not all Cauchy products of convergent complex series. -/
theorem scottish_book_8.variants.complex_factors :
    type_of% _root_.ScottishBook8.scottish_book_8.variants.complex_factors := by
  intro H
  have hcov : ⋃ n, FC n = Set.univ := by
    refine Set.eq_univ_of_forall fun t ↦ ?_
    obtain ⟨a, b, ⟨α, ha⟩, ⟨β, hb⟩, hab⟩ := H (c t) ⟨0, cesaro_c t⟩
    have bdd : ∀ f : ℕ → ℂ, ∀ γ, Tendsto (fun N ↦ ∑ n ∈ range N, f n) atTop (𝓝 γ) →
        ∃ C, ∀ k, ‖∑ i ∈ range (k + 1), f i‖ ≤ C := by
      intro f γ hf
      obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1
        (Metric.isBounded_range_of_tendsto _ (hf.comp (tendsto_add_atTop_nat 1)))
      exact ⟨C, fun k ↦ hC _ ⟨k, rfl⟩⟩
    obtain ⟨CA, hCA⟩ := bdd a α ha
    obtain ⟨CB, hCB⟩ := bdd b β hb
    refine Set.mem_iUnion.2 ⟨⌈max CA CB⌉₊, fun k ↦ ∑ i ∈ range (k + 1), a i,
      fun k ↦ ∑ i ∈ range (k + 1), b i, fun k ↦ ?_, fun k ↦ ?_, fun N ↦ ?_⟩
    · beta_reduce; exact (hCA k).trans ((le_max_left _ _).trans (Nat.le_ceil _))
    · beta_reduce; exact (hCB k).trans ((le_max_right _ _).trans (Nat.le_ceil _))
    · rw [← sum_sum_cauchy a b _ hab N, ← sum_sum_d2 (w t) (w_zero t) N]
      push_cast [c]
      rfl
  obtain ⟨n, t₀, ht₀⟩ := nonempty_interior_of_iUnion_of_closed isClosed_FC hcov
  have hnhds : FC n ∈ 𝓝 t₀ := mem_interior_iff_mem_nhds.1 ht₀
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, s, hs, hIs⟩ := hnhds
  have hev : ∀ᶠ J : ℕ in atTop, 8 * √2 * (n : ℝ) ^ 2 < (3 / 2 : ℝ) ^ J :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_gt_atTop _
  obtain ⟨J, hJ, hJI⟩ := (hev.and (eventually_gt_atTop (I.sup id))).exists
  have hJnot : J ∉ I := fun h ↦ by
    have := le_sup (f := id) h; simp at this; omega
  have hmem : ∀ b : Bool, Function.update t₀ J b ∈ FC n := fun b ↦ hIs fun i hi ↦ by
    rw [Function.update_of_ne (by rintro rfl; exact hJnot hi)]
    exact mem_of_mem_nhds (hs i)
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := hmem true
  obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := hmem false
  have hdiff : ∀ N, w (Function.update t₀ J true) N - w (Function.update t₀ J false) N =
      (48 : ℝ) ^ J * blk J N := by
    intro N
    by_cases hN : Nat.log 4 N = J
    · simp [w, hN]
    · have hb : blk J N = 0 := by
        by_contra hb; exact hN (log_eq_of_blk_ne_zero hb)
      simp [w, Function.update_of_ne hN, hb]
  set L := 2 * 4 ^ J
  have hP : ∑ N ∈ range L, blk J N * ((48 : ℝ) ^ J * blk J N) = (3 / 4 : ℝ) ^ J := by
    simp_rw [mul_left_comm (blk J _)]
    rw [← mul_sum, sum_blk_sq, ← pow_mul, show J * 2 = J + J by ring, pow_add, ← mul_pow,
      ← mul_pow, ← mul_pow]
    norm_num
  have hP' : (((3 / 4 : ℝ) ^ J : ℝ) : ℂ) =
      ∑ N ∈ range L, (blk J N : ℂ) * ∑ k ∈ range (N + 1), x₁ k * y₁ (N - k) -
        ∑ N ∈ range L, (blk J N : ℂ) * ∑ k ∈ range (N + 1), x₂ k * y₂ (N - k) := by
    rw [← hP, ← sum_sub_distrib]
    push_cast
    refine sum_congr rfl fun N _ ↦ ?_
    rw [← h₁ N, ← h₂ N, ← mul_sub]
    congr 1
    exact_mod_cast (hdiff N).symm
  have hle : (3 / 4 : ℝ) ^ J ≤ 2 * (n * (4 * √2 * n * (1 / 2) ^ J)) := by
    have h0 : ‖(((3 / 4 : ℝ) ^ J : ℝ) : ℂ)‖ = (3 / 4 : ℝ) ^ J := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← h0, hP']
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_pairing_le J n x₁ y₁ hx₁ hy₁, norm_pairing_le J n x₂ y₂ hx₂ hy₂]
  have h34 : (3 / 4 : ℝ) ^ J = (3 / 2) ^ J * (1 / 2) ^ J := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (1 / 2) ^ J := by positivity
  rw [h34] at hle
  nlinarith

example : type_of% scottish_book_8.variants.complex_factors =
    type_of% _root_.ScottishBook8.scottish_book_8.variants.complex_factors := rfl

/-- **Scottish Book Problem 8 over `ℂ`: negative answer**, from the form with complex factors. -/
theorem scottish_book_8.variants.complex :
    type_of% _root_.ScottishBook8.scottish_book_8.variants.complex := by
  intro H
  apply scottish_book_8.variants.complex_factors
  rintro c ⟨s, hs⟩
  refine H (fun n ↦ (c n : ℂ)) ⟨s, ?_⟩
  have := (Complex.continuous_ofReal.tendsto s).comp hs
  simpa [Function.comp_def] using this

example : type_of% scottish_book_8.variants.complex =
    type_of% _root_.ScottishBook8.scottish_book_8.variants.complex := rfl

end Funktor.ScottishBook8
