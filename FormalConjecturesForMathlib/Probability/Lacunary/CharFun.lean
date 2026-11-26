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

public import FormalConjecturesForMathlib.Probability.Lacunary.Estimates
public import FormalConjecturesForMathlib.Probability.Lacunary.Riesz

/-!
# The characteristic functions in Kac's theorem

For `r` super-increasing from `m` on (`SuperInc r (Ico m n)` for all `n`; the terms from `m` on are
then positive, the first `m` are arbitrary),
`∫₀¹ exp (i t S_n(x) / √n) dx → exp (-t² / 4)`, where `S_n(x) = ∑_{k < n} sin (2π r_k x)`.
The first `m` terms change the integrand by at most `|t| m / √n`; for the others,
`e^{iu} ≈ (1 + iu) e^{-u²/2}` (`norm_exp_mul_I_sub_le`), the Riesz product has integral `1`
(`integral_prod_one_add`), and `∑ u_k²` is close to `t²/2` (orthogonality, `integral_sq_sum_cos`).

The pointwise estimate `norm_exp_sub_P_le` combines the splitting `mul_S_div_eq`, the product form
`P_mul_exp_neg_Q_div_two` of `P e^{-Q/2}`, the phase shift bound `norm_exp_add_mul_I_sub_le` and
the counting bound `card_Ico_mul_two_mul_div_sqrt_pow_le`. The integrated estimate
`norm_integral_exp_sub_le` uses the three-term decomposition
`intervalIntegral.integral_eq_sub_add_mul_sub_add`, `continuous_P`, `continuous_Q` and
`integral_P`. The limit `tendsto_integral_exp` follows from the rewritten bound
`norm_integral_exp_sub_le_inv_sqrt`, the limit `tendsto_mul_inv_sqrt_add_mul_inv` and
`abs_le_sqrt_of_ceil_lt`. The bound `integral_abs_sum_cos_le` on `∫₀¹ |∑ cos (4π r_k x)|` passes
from `L²` to `L¹` with `integral_abs_le_add_integral_sq_div` (from the pointwise AM-GM bound
`abs_le_add_sq_div_two_mul_sqrt`) and `add_div_two_mul_sqrt_le`.
-/

@[expose] public section

open Complex Real MeasureTheory intervalIntegral Finset Filter Topology

namespace Lacunary

variable (r : ℕ → ℕ)

/-- The partial sums. -/
noncomputable def S (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, Real.sin (2 * π * r k * x)

theorem continuous_S (n : ℕ) : Continuous (S r n) := by
  unfold S; fun_prop

/-- `‖e^{ia} - e^{ib}‖ ≤ |a - b|`. -/
theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (a * I) - Complex.exp (b * I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * I) - Complex.exp (b * I) =
      Complex.exp (b * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

/-- `|e^{-a} - e^{-b}| ≤ |a - b|` for `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [h2]
  have h3 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h4 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have h5 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
        mul_le_mul h5 h3 h4 zero_le_one
    _ = -(a - b) := by ring

/-- The Riesz product factor. -/
noncomputable def P (t : ℝ) (m n : ℕ) (x : ℝ) : ℂ :=
  ∏ k ∈ Ico m n, (1 + ((t / Real.sqrt n : ℝ) : ℂ) * I * Real.sin (2 * π * r k * x))

/-- The sum of squares. -/
noncomputable def Q (t : ℝ) (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Ico m n, (t / Real.sqrt n * Real.sin (2 * π * r k * x)) ^ 2

theorem Q_nonneg (t : ℝ) (m n : ℕ) (x : ℝ) : 0 ≤ Q r t m n x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A sum of `m` sines has absolute value at most `m`. -/
theorem abs_sum_range_sin_le (a : ℕ → ℝ) (m : ℕ) : |∑ k ∈ range m, Real.sin (a k)| ≤ m :=
  (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun _ _ ↦ Real.abs_sin_le_one _).trans (by simp)

/-- **Product of Taylor approximations.** If `|u k| ≤ c ≤ 1` on `s`, then `e^{i ∑ u_k}` is within
`#s · 2c³` of `∏ (1 + i u_k) e^{-u_k²/2}`. -/
theorem norm_exp_sum_mul_I_sub_prod_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) {c : ℝ}
    (hc : c ≤ 1) (hu : ∀ k ∈ s, |u k| ≤ c) :
    ‖Complex.exp ((∑ k ∈ s, u k : ℝ) * I) -
        ∏ k ∈ s, (1 + (u k : ℂ) * I) * (Real.exp (-(u k) ^ 2 / 2) : ℂ)‖ ≤ s.card * (2 * c ^ 3) := by
  have hprod : Complex.exp ((∑ k ∈ s, u k : ℝ) * I) = ∏ k ∈ s, Complex.exp ((u k : ℂ) * I) := by
    rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
  rw [hprod]
  refine (norm_prod_sub_prod_le s _ _ (fun k _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    (fun k _ ↦ norm_one_add_mul_I_mul_exp_le (u k))).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun k hk ↦ (norm_exp_mul_I_sub_le ((hu k hk).trans hc)).trans
    (by gcongr; exact hu k hk)

/- ### The pointwise estimate -/

/-- Moving a real summand out of a phase costs at most its absolute value:
`‖e^{i(a + b)} - z‖ ≤ |a| + ‖e^{ib} - z‖`. -/
theorem norm_exp_add_mul_I_sub_le (a b : ℝ) (z : ℂ) :
    ‖Complex.exp ((a + b : ℝ) * I) - z‖ ≤ |a| + ‖Complex.exp (b * I) - z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (b * I)) _).trans
    (add_le_add_left ?_ _)
  exact (norm_exp_sub_exp_le _ _).trans (by rw [add_sub_cancel_right])

/-- Splitting the scaled partial sum `t S_n(x) / c` into the first `m` terms and the scaled tail
`∑_{m ≤ k < n} (t / c) sin (2π r_k x)`. -/
theorem mul_S_div_eq {m n : ℕ} (hmn : m ≤ n) (t c x : ℝ) :
    t * S r n x / c = t * (∑ k ∈ range m, Real.sin (2 * π * r k * x)) / c +
      ∑ k ∈ Ico m n, t / c * Real.sin (2 * π * r k * x) := by
  rw [S, ← sum_range_add_sum_Ico _ hmn, mul_add, add_div]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  exact sum_congr rfl fun k _ ↦ by ring

/-- `P e^{-Q/2}` is the product of the factors `(1 + i u_k) e^{-u_k²/2}`, where
`u_k = (t / √n) sin (2π r_k x)`. -/
theorem P_mul_exp_neg_Q_div_two (t : ℝ) (m n : ℕ) (x : ℝ) :
    P r t m n x * (Real.exp (-Q r t m n x / 2) : ℂ) =
      ∏ k ∈ Ico m n, (1 + ((t / Real.sqrt n * Real.sin (2 * π * r k * x) : ℝ) : ℂ) * I) *
        (Real.exp (-(t / Real.sqrt n * Real.sin (2 * π * r k * x)) ^ 2 / 2) : ℂ) := by
  rw [Finset.prod_mul_distrib, P, Q]
  congr 1
  · exact prod_congr rfl fun k _ ↦ by push_cast; ring
  · rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- `#(Ico m n) · 2 (a / √n)³ ≤ 2 a³ / √n` for `a ≥ 0` and `n > 0`. -/
theorem card_Ico_mul_two_mul_div_sqrt_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ((Ico m n).card : ℝ) * (2 * (a / Real.sqrt n) ^ 3) ≤ 2 * a ^ 3 / Real.sqrt n := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  calc _ ≤ (Real.sqrt n * Real.sqrt n) * (2 * (a / Real.sqrt n) ^ 3) := by
        rw [Real.mul_self_sqrt (by positivity), Nat.card_Ico]
        gcongr
        exact_mod_cast Nat.sub_le n m
    _ = 2 * a ^ 3 / Real.sqrt n := by field_simp

/-- The integrand is close to `P e^{-Q/2}`. -/
theorem norm_exp_sub_P_le {t : ℝ} {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) (ht : |t| ≤ Real.sqrt n)
    (x : ℝ) :
    ‖Complex.exp ((t * S r n x / Real.sqrt n : ℝ) * I) -
        P r t m n x * (Real.exp (-Q r t m n x / 2) : ℂ)‖ ≤
      |t| * m / Real.sqrt n + 2 * |t| ^ 3 / Real.sqrt n := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hA : |t * (∑ k ∈ range m, Real.sin (2 * π * r k * x)) / Real.sqrt n| ≤
      |t| * m / Real.sqrt n := by
    rw [abs_div, abs_mul, abs_of_pos hsq]
    gcongr
    exact abs_sum_range_sin_le _ m
  have hu : ∀ k ∈ Ico m n,
      |t / Real.sqrt n * Real.sin (2 * π * r k * x)| ≤ |t| / Real.sqrt n := fun k _ ↦ by
    rw [abs_mul, abs_div, abs_of_pos hsq]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  rw [mul_S_div_eq r hmn, P_mul_exp_neg_Q_div_two]
  refine (norm_exp_add_mul_I_sub_le _ _ _).trans (add_le_add hA ?_)
  exact (norm_exp_sum_mul_I_sub_prod_le (Ico m n) _ ((div_le_one hsq).2 ht) hu).trans
    (card_Ico_mul_two_mul_div_sqrt_pow_le (abs_nonneg t) m hn)

/- ### The integrated estimate -/

/-- The Riesz product factor is continuous. -/
theorem continuous_P (t : ℝ) (m n : ℕ) : Continuous (P r t m n) := by
  unfold P; fun_prop

/-- The sum of squares is continuous. -/
theorem continuous_Q (t : ℝ) (m n : ℕ) : Continuous (Q r t m n) := by
  unfold Q; fun_prop

/-- The Riesz product `P` has integral `1` over `[0, 1]`. -/
theorem integral_P {t : ℝ} {m n : ℕ} (hF : SuperInc r (Ico m n)) :
    ∫ x in (0 : ℝ)..1, P r t m n x = 1 :=
  integral_prod_one_add hF (((t / Real.sqrt n : ℝ) : ℂ) * I)

/-- `‖P‖ ≤ e^{Q/2}`. -/
theorem norm_P_le (t : ℝ) (m n : ℕ) (x : ℝ) : ‖P r t m n x‖ ≤ Real.exp (Q r t m n x / 2) := by
  rw [P, norm_prod, Q, Finset.sum_div, Real.exp_sum]
  refine prod_le_prod (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  set u := t / Real.sqrt n * Real.sin (2 * π * r k * x)
  have h := norm_one_add_mul_I_mul_exp_le u
  have he : (1 : ℂ) + ((t / Real.sqrt n : ℝ) : ℂ) * I * (Real.sin (2 * π * r k * x) : ℂ) =
      1 + (u : ℂ) * I := by simp only [u]; push_cast; ring
  rw [he]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have hpos := Real.exp_pos (u ^ 2 / 2)
  have : Real.exp (-u ^ 2 / 2) * Real.exp (u ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  nlinarith [norm_nonneg ((1 : ℂ) + (u : ℂ) * I)]

theorem Q_le {t : ℝ} {m n : ℕ} (hn : 0 < n) (x : ℝ) : Q r t m n x ≤ t ^ 2 := by
  calc Q r t m n x ≤ ∑ k ∈ Ico m n, t ^ 2 / n := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        have : Real.sin (2 * π * r k * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        calc t ^ 2 / n * Real.sin (2 * π * r k * x) ^ 2 ≤ t ^ 2 / n * 1 := by gcongr
          _ = _ := mul_one _
    _ = (Ico m n).card * (t ^ 2 / n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (t ^ 2 / n) := by
        gcongr; rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le n m
    _ = t ^ 2 := by field_simp

/-- `e^{-Q/2}` is close to `e^{-t² |F| / (4n)}`, with error given by a sum of cosines. -/
theorem abs_exp_Q_sub_le (t : ℝ) (m n : ℕ) (x : ℝ) :
    |Real.exp (-Q r t m n x / 2) - Real.exp (-(t ^ 2 * (Ico m n).card / (4 * n)))| ≤
      t ^ 2 / (4 * n) * |∑ k ∈ Ico m n, Real.cos (4 * π * r k * x)| := by
  have h := abs_exp_neg_sub_le (a := Q r t m n x / 2) (b := t ^ 2 * (Ico m n).card / (4 * n))
    (by have := Q_nonneg r t m n x; positivity) (by positivity)
  rw [neg_div] at ⊢
  refine h.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Q]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : Q r t m n x / 2 - t ^ 2 * (Ico m n).card / (4 * n) =
      -(t ^ 2 / (4 * n) * ∑ k ∈ Ico m n, Real.cos (4 * π * r k * x)) := by
    rw [Q]
    have hs : ∀ k, (t / Real.sqrt n * Real.sin (2 * π * r k * x)) ^ 2 =
        t ^ 2 / n * ((1 - Real.cos (4 * π * r k * x)) / 2) := by
      intro k
      rw [mul_pow, div_pow, Real.sq_sqrt hn'.le, Real.sin_sq_eq_half_sub,
        show 2 * (2 * π * r k * x) = 4 * π * r k * x by ring]
      ring
    simp_rw [hs]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_one]
    generalize (∑ k ∈ Ico m n, Real.cos (4 * π * r k * x)) = C
    field_simp
    ring
  rw [hq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]

/-- Super-increasing positive sequences are injective. -/
theorem injOn_of_superInc {F : Finset ℕ} (hF : SuperInc r F) : Set.InjOn r F := by
  intro j hj k hk hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hF k hk
    have : r j ≤ ∑ i ∈ F.filter (· < k), r i :=
      single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (mem_filter.2 ⟨hj, h⟩)
    omega
  · have := hF j hj
    have : r k ≤ ∑ i ∈ F.filter (· < j), r i :=
      single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (mem_filter.2 ⟨hk, h⟩)
    omega

/- ### `L¹` bounds from `L²` bounds -/

/-- The AM-GM bound `|y| ≤ (a + y²) / (2 √a)` for `a > 0`. -/
theorem abs_le_add_sq_div_two_mul_sqrt {a : ℝ} (ha : 0 < a) (y : ℝ) :
    |y| ≤ (a + y ^ 2) / (2 * Real.sqrt a) := by
  rw [le_div_iff₀ (by positivity)]
  have : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha.le).symm
  nlinarith [sq_nonneg (Real.sqrt a - |y|), sq_abs y]

/-- For a continuous `g` and `a > 0`, `∫₀¹ |g| ≤ (a + ∫₀¹ g²) / (2 √a)`. -/
theorem integral_abs_le_add_integral_sq_div {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (ha : 0 < a) :
    ∫ x in (0 : ℝ)..1, |g x| ≤ (a + ∫ x in (0 : ℝ)..1, g x ^ 2) / (2 * Real.sqrt a) := by
  calc ∫ x in (0 : ℝ)..1, |g x| ≤ ∫ x in (0 : ℝ)..1, (a + g x ^ 2) / (2 * Real.sqrt a) :=
        intervalIntegral.integral_mono_on zero_le_one (hg.abs.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦
            abs_le_add_sq_div_two_mul_sqrt ha (g x)
    _ = (a + ∫ x in (0 : ℝ)..1, g x ^ 2) / (2 * Real.sqrt a) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add
          intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp

/-- If `0 < a` and `b ≤ a`, then `(a + b) / (2 √a) ≤ √a`. -/
theorem add_div_two_mul_sqrt_le {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) :
    (a + b) / (2 * Real.sqrt a) ≤ Real.sqrt a := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt ha.le]

/-- `∫₀¹ |∑_{k ∈ F} cos (4π r_k x)| ≤ √n` for `F = Ico m n`. -/
theorem integral_abs_sum_cos_le {m n : ℕ} (hn : 0 < n) (hF : SuperInc r (Ico m n)) :
    ∫ x in (0 : ℝ)..1, |∑ k ∈ Ico m n, Real.cos (4 * π * r k * x)| ≤ Real.sqrt n := by
  refine (integral_abs_le_add_integral_sq_div (by fun_prop) (Nat.cast_pos.2 hn)).trans ?_
  rw [integral_sq_sum_cos (fun k hk ↦ (Nat.zero_le _).trans_lt (hF k hk)) (injOn_of_superInc r hF)]
  refine add_div_two_mul_sqrt_le (Nat.cast_pos.2 hn) ?_
  have : ((Ico m n).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le n m
  linarith

/-- `e^{-t² |Ico m n| / (4n)}` is close to `e^{-t² / 4}`. -/
theorem abs_exp_card_sub_exp_le (t : ℝ) {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    |Real.exp (-(t ^ 2 * (Ico m n).card / (4 * n))) - Real.exp (-t ^ 2 / 4)| ≤
      t ^ 2 * m / (4 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [neg_div]
  refine (abs_exp_neg_sub_le (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [Nat.card_Ico, Nat.cast_sub hmn]
  rw [show t ^ 2 * (n - m : ℝ) / (4 * n) - t ^ 2 / 4 = -(t ^ 2 * m / (4 * n)) by
    field_simp; ring]
  rw [abs_neg, abs_of_nonneg (by positivity)]

/-- The Riesz product against `e^{-Q/2} - e^{-t² |Ico m n| / (4n)}` has small integral. -/
theorem norm_integral_P_mul_sub_le (t : ℝ) {m n : ℕ} (hn : 0 < n) (hF : SuperInc r (Ico m n)) :
    ‖∫ x in (0 : ℝ)..1, P r t m n x *
        ((Real.exp (-Q r t m n x / 2) : ℂ) - Real.exp (-(t ^ 2 * (Ico m n).card / (4 * n))))‖ ≤
      Real.exp (t ^ 2 / 2) * (t ^ 2 / (4 * n)) * Real.sqrt n := by
  have hcP : Continuous (P r t m n) := by unfold P; fun_prop
  have hcQ : Continuous (Q r t m n) := by unfold Q; fun_prop
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc ∫ x in (0 : ℝ)..1, ‖P r t m n x *
        ((Real.exp (-Q r t m n x / 2) : ℂ) - Real.exp (-(t ^ 2 * (Ico m n).card / (4 * n))))‖
      ≤ ∫ x in (0 : ℝ)..1, Real.exp (t ^ 2 / 2) * (t ^ 2 / (4 * n)) *
          |∑ k ∈ Ico m n, Real.cos (4 * π * r k * x)| := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ ?_
        rw [norm_mul, mul_assoc]
        refine mul_le_mul ((norm_P_le r t m n x).trans (Real.exp_le_exp.2 ?_)) ?_
          (norm_nonneg _) (Real.exp_pos _).le
        · linarith [Q_le r (t := t) (m := m) hn x]
        · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact abs_exp_Q_sub_le r t m n x
    _ = Real.exp (t ^ 2 / 2) * (t ^ 2 / (4 * n)) *
          ∫ x in (0 : ℝ)..1, |∑ k ∈ Ico m n, Real.cos (4 * π * r k * x)| :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ Real.exp (t ^ 2 / 2) * (t ^ 2 / (4 * n)) * Real.sqrt n := by
        gcongr
        exact integral_abs_sum_cos_le r hn hF

/-- **Three-term decomposition** of an interval integral:
`∫ e = ∫ (e - p q) + ∫ p (q - c) + c ∫ p`. -/
theorem _root_.intervalIntegral.integral_eq_sub_add_mul_sub_add {e p q : ℝ → ℂ} {a b : ℝ}
    (c : ℂ) (he : IntervalIntegrable e volume a b)
    (hpq : IntervalIntegrable (fun x ↦ p x * q x) volume a b)
    (hp : IntervalIntegrable p volume a b) :
    ∫ x in a..b, e x =
      (∫ x in a..b, (e x - p x * q x)) + (∫ x in a..b, p x * (q x - c)) +
        c * ∫ x in a..b, p x := by
  rw [intervalIntegral.integral_sub he hpq,
    show (fun x ↦ p x * (q x - c)) = fun x ↦ p x * q x - c * p x by funext x; ring,
    intervalIntegral.integral_sub hpq (hp.const_mul c), intervalIntegral.integral_const_mul]
  ring

/-- The quantitative form of `tendsto_integral_exp` for one `n`. -/
theorem norm_integral_exp_sub_le {t : ℝ} {m n : ℕ} (hF : SuperInc r (Ico m n)) (hmn : m ≤ n)
    (hn : 0 < n) (ht : |t| ≤ Real.sqrt n) :
    ‖(∫ x in (0 : ℝ)..1, Complex.exp ((t * S r n x / Real.sqrt n : ℝ) * I)) -
        (Real.exp (-t ^ 2 / 4) : ℂ)‖ ≤
      (|t| * m / Real.sqrt n + 2 * |t| ^ 3 / Real.sqrt n) +
        Real.exp (t ^ 2 / 2) * (t ^ 2 / (4 * n)) * Real.sqrt n + t ^ 2 * m / (4 * n) := by
  have hcE : Continuous fun x ↦ (Real.exp (-Q r t m n x / 2) : ℂ) := by
    have := continuous_Q r t m n; fun_prop
  have hce : Continuous fun x ↦ Complex.exp ((t * S r n x / Real.sqrt n : ℝ) * I) := by
    have := continuous_S r n; fun_prop
  have hcP := continuous_P r t m n
  rw [intervalIntegral.integral_eq_sub_add_mul_sub_add
    (Real.exp (-(t ^ 2 * (Ico m n).card / (4 * n))) : ℂ) (hce.intervalIntegrable _ _)
    ((hcP.mul hcE).intervalIntegrable _ _) (hcP.intervalIntegrable _ _), integral_P r hF,
    mul_one, add_sub_assoc]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    fun x (_ : x ∈ Set.uIoc 0 1) ↦ norm_exp_sub_P_le r hmn hn ht x
  rw [sub_zero, abs_one, mul_one] at h1
  have h3 : ‖(Real.exp (-(t ^ 2 * (Ico m n).card / (4 * n))) : ℂ) - Real.exp (-t ^ 2 / 4)‖ ≤
      t ^ 2 * m / (4 * n) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_exp_card_sub_exp_le t hmn hn
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 (norm_integral_P_mul_sub_le r t hn hF))) h3)

/- ### The limit -/

/-- `K / √n + L / n → 0` as `n → ∞`. -/
theorem tendsto_mul_inv_sqrt_add_mul_inv (K L : ℝ) :
    Tendsto (fun n : ℕ ↦ K * (Real.sqrt n)⁻¹ + L * (n : ℝ)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using (h1.const_mul K).add (h2.const_mul L)

/-- If `⌈t²⌉₊ < n`, then `|t| ≤ √n`. -/
theorem abs_le_sqrt_of_ceil_lt {t : ℝ} {n : ℕ} (hn : ⌈t ^ 2⌉₊ < n) : |t| ≤ Real.sqrt n := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have : t ^ 2 ≤ ⌈t ^ 2⌉₊ := Nat.le_ceil _
  have : (⌈t ^ 2⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

/-- `norm_integral_exp_sub_le` with the bound written as `K / √n + (t² m / 4) / n`, where
`K = |t| m + 2 |t|³ + e^{t²/2} t² / 4`. -/
theorem norm_integral_exp_sub_le_inv_sqrt {t : ℝ} {m n : ℕ} (hF : SuperInc r (Ico m n))
    (hmn : m ≤ n) (hn : 0 < n) (ht : |t| ≤ Real.sqrt n) :
    ‖(∫ x in (0 : ℝ)..1, Complex.exp ((t * S r n x / Real.sqrt n : ℝ) * I)) -
        (Real.exp (-t ^ 2 / 4) : ℂ)‖ ≤
      (|t| * m + 2 * |t| ^ 3 + Real.exp (t ^ 2 / 2) * (t ^ 2 / 4)) * (Real.sqrt n)⁻¹ +
        t ^ 2 * m / 4 * (n : ℝ)⁻¹ := by
  refine (norm_integral_exp_sub_le r hF hmn hn ht).trans (le_of_eq ?_)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  generalize Real.sqrt (n : ℝ) = s at hnn hsq ⊢
  rw [hnn]
  field_simp

/-- **Characteristic functions of lacunary sums.** If `r` is super-increasing from `m` on,
`∫₀¹ exp (i t S_n(x) / √n) dx → exp (-t² / 4)`. -/
theorem tendsto_integral_exp {m : ℕ} (hsup : ∀ n, SuperInc r (Ico m n)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, Complex.exp ((t * S r n x / Real.sqrt n : ℝ) * I))
      atTop (𝓝 (Real.exp (-t ^ 2 / 4) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_mul_inv_sqrt_add_mul_inv
      (|t| * m + 2 * |t| ^ 3 + Real.exp (t ^ 2 / 2) * (t ^ 2 / 4)) (t ^ 2 * m / 4))
  filter_upwards [eventually_ge_atTop (m + 1), eventually_ge_atTop (⌈t ^ 2⌉₊ + 1)] with n hn1 hn2
  exact norm_integral_exp_sub_le_inv_sqrt r (hsup n) (by omega) (by omega)
    (abs_le_sqrt_of_ceil_lt hn2)

end Lacunary
