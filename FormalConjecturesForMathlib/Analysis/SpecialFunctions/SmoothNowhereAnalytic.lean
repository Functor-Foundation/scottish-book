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

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import FormalConjecturesForMathlib.Analysis.Analytic.IteratedDerivBound

/-!
# A smooth function that is analytic nowhere

The function `F x = ∑ⱼ λⱼ ^ (-3j) cos (λⱼ x)`, with integer frequencies `λⱼ` growing so fast that
at the orders `3k + 4` and `3k + 5` the `(k + 1)`-st term dominates the others, is smooth, and at
every point its derivatives beat every Cauchy bound `C n! / ρⁿ`. Hence its Taylor series has radius
of convergence `0` at every point, and it is analytic at no point.

## Main results

* `Real.exists_contDiff_forall_lt_abs_iteratedDeriv`: a smooth `F : ℝ → ℝ` such that at every
  point `x`, for all `C > 0` and `0 < ρ ≤ 1`, some derivative satisfies `C n! / ρⁿ < |F⁽ⁿ⁾ x|`.
* `Real.exists_contDiff_forall_not_analyticAt`: a smooth `F : ℝ → ℝ` analytic at no point.

The auxiliary definitions live in the namespace `Real.SmoothNowhereAnalytic`. There,
`abs_iteratedDeriv_u_three_mul_add` computes the derivatives of the `j`-th term at the orders
`3j + e`, `L_le_abs_iteratedDeriv_u_add_abs` shows that the `j`-th term dominates at the orders
`3j + 1`, `3j + 2`, and `L_succ` is the recursion for the frequencies as real numbers. The
Cauchy bounds are handled by `mul_factorial_div_pow_le_mul_factorial_div_pow` (monotonicity in the
order), `two_mul_mul_factorial_div_pow_lt` (the dominant term beats twice the bound) and
`exists_nat_two_le_add_two_mul_and_le` (the choice of the index `k`).
-/

@[expose] public section

open Set Filter Topology Real
open scoped Nat NNReal ENNReal ContDiff

namespace Real.SmoothNowhereAnalytic


/- ### Derivatives of the cosine -/

lemma one_le_abs_cos_add_abs_sin (y : ℝ) : 1 ≤ |cos y| + |sin y| := by
  have h1 := abs_cos_le_one y
  have h2 := abs_sin_le_one y
  have h3 := sin_sq_add_cos_sq y
  have h4 : cos y ^ 2 ≤ |cos y| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (cos y)]
  have h5 : sin y ^ 2 ≤ |sin y| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (sin y)]
  linarith

lemma one_le_abs_iteratedDeriv_cos (m : ℕ) (y : ℝ) :
    1 ≤ |iteratedDeriv m cos y| + |iteratedDeriv (m + 1) cos y| := by
  have key := one_le_abs_cos_add_abs_sin y
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [iteratedDeriv_even_cos, iteratedDeriv_odd_cos]
    simpa [abs_mul, abs_pow] using key
  · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, iteratedDeriv_odd_cos, iteratedDeriv_even_cos]
    simpa [abs_mul, abs_pow, add_comm] using key

/- ### The frequencies -/

/-- The frequencies `λₖ`; `lam (k + 1)` is twice the bound `(k + 1) λₖ ^ (3k + 5)` on the earlier
terms, plus twice the bound `1` on the later terms (once for each of the orders `3k + 4`, `3k + 5`),
plus the target `(3k + 5)! (k + 2) ^ (3k + 5)`. -/
def lam : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * (k + 1) * lam k ^ (3 * k + 5) + 2 + (3 * k + 5)! * (k + 2) ^ (3 * k + 5)

lemma two_le_lam (k : ℕ) : 2 ≤ lam k := by
  cases k with
  | zero => simp [lam]
  | succ k => simp only [lam]; omega

lemma lam_le_succ (k : ℕ) : lam k ≤ lam (k + 1) := by
  have h2 := two_le_lam k
  have h1 : lam k ≤ lam k ^ (3 * k + 5) := Nat.le_self_pow (by omega) _
  have h3 : lam k ^ (3 * k + 5) ≤ 2 * (k + 1) * lam k ^ (3 * k + 5) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [lam]
  omega

lemma lam_mono : Monotone lam := monotone_nat_of_le_succ lam_le_succ

/-- `λₖ` as a real number. -/
noncomputable abbrev L (k : ℕ) : ℝ := (lam k : ℝ)

lemma two_le_L (k : ℕ) : (2 : ℝ) ≤ L k := by exact_mod_cast two_le_lam k

lemma L_pos (k : ℕ) : 0 < L k := by linarith [two_le_L k]

/- ### The function -/

/-- The `j`-th term `λⱼ ^ (-3j) cos (λⱼ x)`. -/
noncomputable def u (j : ℕ) (x : ℝ) : ℝ := (L j ^ (3 * j))⁻¹ * cos (L j * x)

/-- The smooth, nowhere analytic function. -/
noncomputable def F (x : ℝ) : ℝ := ∑' j, u j x

lemma contDiff_u (j : ℕ) : ContDiff ℝ ⊤ (u j) := by
  unfold u
  fun_prop

lemma iteratedDeriv_u (n j : ℕ) (x : ℝ) :
    iteratedDeriv n (u j) x = (L j ^ (3 * j))⁻¹ * (L j ^ n * iteratedDeriv n cos (L j * x)) := by
  have h1 : iteratedDeriv n (u j) x =
      (L j ^ (3 * j))⁻¹ * iteratedDeriv n (fun y ↦ cos (L j * y)) x :=
    iteratedDeriv_const_mul_field _ _
  rw [h1, iteratedDeriv_comp_const_mul (contDiff_cos.of_le le_top) (L j)]

/-- The bound `λⱼ ^ n / λⱼ ^ (3j)` on the `n`-th derivative of the `j`-th term. -/
noncomputable def v (n j : ℕ) : ℝ := L j ^ n / L j ^ (3 * j)

lemma abs_iteratedDeriv_u_le (n j : ℕ) (x : ℝ) : |iteratedDeriv n (u j) x| ≤ v n j := by
  rw [iteratedDeriv_u, v, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos (L_pos j) _)),
    abs_of_pos (pow_pos (L_pos j) n), div_eq_inv_mul]
  have := abs_iteratedDeriv_cos_le_one n (L j * x)
  have hp : 0 < L j ^ n := pow_pos (L_pos j) n
  gcongr
  calc L j ^ n * |iteratedDeriv n cos (L j * x)| ≤ L j ^ n * 1 := by gcongr
    _ = L j ^ n := mul_one _

lemma v_nonneg (n j : ℕ) : 0 ≤ v n j := div_nonneg (pow_pos (L_pos j) n).le (pow_pos (L_pos j) _).le

/-- `λ ^ n / λ ^ (n + e) ≤ (1/2) ^ e` for `λ ≥ 2`. -/
lemma pow_div_pow_add_le {l : ℝ} (hl : 2 ≤ l) (n e : ℕ) : l ^ n / l ^ (n + e) ≤ (1 / 2) ^ e := by
  have hl0 : 0 < l := by linarith
  rw [pow_add, div_mul_eq_div_div, div_self (pow_pos hl0 n).ne', one_div, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hl e)

lemma summable_v (n : ℕ) : Summable (v n) := by
  rw [← summable_nat_add_iff n]
  refine Summable.of_nonneg_of_le (fun j ↦ v_nonneg _ _) (fun j ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h := pow_div_pow_add_le (two_le_L (j + n)) n (2 * n + 3 * j)
  rw [show n + (2 * n + 3 * j) = 3 * (j + n) by ring] at h
  refine h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

lemma norm_iteratedFDeriv_u_le (n j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ n (u j) x‖ ≤ v n j := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact abs_iteratedDeriv_u_le n j x

lemma contDiff_F : ContDiff ℝ ∞ F :=
  contDiff_tsum (N := (⊤ : ℕ∞)) (fun j ↦ (contDiff_u j).of_le le_top)
    (fun k _ ↦ summable_v k) (fun k j x _ ↦ norm_iteratedFDeriv_u_le k j x)

lemma iteratedDeriv_F (n : ℕ) (x : ℝ) : iteratedDeriv n F x = ∑' j, iteratedDeriv n (u j) x := by
  have h := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (fun j ↦ (contDiff_u j).of_le le_top)
    (fun k _ ↦ summable_v k) (fun k j x _ ↦ norm_iteratedFDeriv_u_le k j x) (k := n) le_top x
  rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
  change _ = ∑' j, ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm ∘
    iteratedFDeriv ℝ n (u j)) x
  simp only [Function.comp_apply]
  rw [show F = fun y ↦ ∑' j, u j y from rfl, h]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.toContinuousLinearEquiv.map_tsum

lemma summable_iteratedDeriv_u (n : ℕ) (x : ℝ) : Summable fun j ↦ iteratedDeriv n (u j) x :=
  Summable.of_norm_bounded (summable_v n) fun j ↦ by
    rw [Real.norm_eq_abs]; exact abs_iteratedDeriv_u_le n j x

/- ### Growth of the derivatives -/

lemma L_mono {i j : ℕ} (h : i ≤ j) : L i ≤ L j := by exact_mod_cast lam_mono h

/-- The terms after the dominant index `k + 1` contribute at most `1` at orders `≤ 3k + 5`. -/
lemma abs_tail_le (n k : ℕ) (hn : n ≤ 3 * k + 5) (x : ℝ) :
    |∑' i, iteratedDeriv n (u (i + (k + 2))) x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hasSum_geometric_two' 1) fun i ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_iteratedDeriv_u_le _ _ x).trans ?_
  have h := pow_div_pow_add_le (two_le_L (i + (k + 2))) n (3 * (i + (k + 2)) - n)
  rw [Nat.add_sub_cancel' (by omega)] at h
  have he : i + 1 ≤ 3 * (i + (k + 2)) - n := by omega
  refine h.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) he).trans (le_of_eq ?_))
  rw [pow_succ, one_div_pow]
  ring

/-- The terms before the dominant index contribute at most `(k + 1) λₖ ^ (3k + 5)`. -/
lemma abs_head_le (n k : ℕ) (hn : n ≤ 3 * k + 5) (x : ℝ) :
    |∑ j ∈ Finset.range (k + 1), iteratedDeriv n (u j) x| ≤ (k + 1) * L k ^ (3 * k + 5) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ j ∈ Finset.range (k + 1), |iteratedDeriv n (u j) x| ≤ L k ^ (3 * k + 5) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (abs_iteratedDeriv_u_le _ _ x).trans ?_
    have h1 : 1 ≤ L j ^ (3 * j) := one_le_pow₀ (by linarith [two_le_L j])
    have h2 : 0 ≤ L j ^ n := (pow_pos (L_pos j) n).le
    calc v n j = L j ^ n / L j ^ (3 * j) := rfl
      _ ≤ L j ^ n := div_le_self h2 h1
      _ ≤ L k ^ n := pow_le_pow_left₀ (L_pos j).le (L_mono hjk) n
      _ ≤ L k ^ (3 * k + 5) := pow_le_pow_right₀ (by linarith [two_le_L k]) hn
  calc ∑ j ∈ Finset.range (k + 1), |iteratedDeriv n (u j) x|
      ≤ ∑ j ∈ Finset.range (k + 1), L k ^ (3 * k + 5) := Finset.sum_le_sum hb
    _ = (k + 1) * L k ^ (3 * k + 5) := by simp

/-- `|F⁽ⁿ⁾ x|` is at least the dominant term minus the rest. -/
lemma abs_iteratedDeriv_F_ge (n k : ℕ) (hn : n ≤ 3 * k + 5) (x : ℝ) :
    |iteratedDeriv n (u (k + 1)) x| - ((k + 1) * L k ^ (3 * k + 5) + 1) ≤
      |iteratedDeriv n F x| := by
  have hs := (summable_iteratedDeriv_u n x).sum_add_tsum_nat_add (k + 2)
  rw [Finset.sum_range_succ] at hs
  rw [iteratedDeriv_F, ← hs]
  have h1 := abs_head_le n k hn x
  have h2 := abs_tail_le n k hn x
  set a := ∑ j ∈ Finset.range (k + 1), iteratedDeriv n (u j) x
  set b := iteratedDeriv n (u (k + 1)) x
  set c := ∑' i, iteratedDeriv n (u (i + (k + 2))) x
  have h3 : |b| ≤ |a + b + c| + |a| + |c| := by
    have e : b = (a + b + c) + (-a) + (-c) := by ring
    calc |b| = |(a + b + c) + (-a) + (-c)| := by rw [← e]
      _ ≤ |a + b + c| + |-a| + |-c| := abs_add_three _ _ _
      _ = |a + b + c| + |a| + |c| := by rw [abs_neg, abs_neg]
  linarith

/-- At the orders `3j + e` the factor `λⱼ ^ (-3j)` cancels: the `(3j + e)`-th derivative of the
`j`-th term has absolute value `λⱼ ^ e |cos⁽³ʲ⁺ᵉ⁾ (λⱼ x)|`. -/
lemma abs_iteratedDeriv_u_three_mul_add (j e : ℕ) (x : ℝ) :
    |iteratedDeriv (3 * j + e) (u j) x| =
      L j ^ e * |iteratedDeriv (3 * j + e) cos (L j * x)| := by
  have hL0 := L_pos j
  rw [iteratedDeriv_u, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hL0 _)),
    abs_of_pos (pow_pos hL0 _), ← mul_assoc, pow_add, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hL0 _).ne', one_mul]

/-- The `j`-th term dominates at the orders `3j + 1` and `3j + 2`: the absolute values of these two
derivatives add up to at least `λⱼ`. -/
lemma L_le_abs_iteratedDeriv_u_add_abs (j : ℕ) (x : ℝ) :
    L j ≤ |iteratedDeriv (3 * j + 1) (u j) x| + |iteratedDeriv (3 * j + 2) (u j) x| := by
  rw [abs_iteratedDeriv_u_three_mul_add, abs_iteratedDeriv_u_three_mul_add, pow_one,
    show 3 * j + 2 = 3 * j + 1 + 1 by ring]
  have hcos := one_le_abs_iteratedDeriv_cos (3 * j + 1) (L j * x)
  have hL := two_le_L j
  have hd := abs_nonneg (iteratedDeriv (3 * j + 1 + 1) cos (L j * x))
  nlinarith [mul_le_mul_of_nonneg_right (show L j ≤ L j ^ 2 by nlinarith) hd]

/-- The recursion for `λ (k + 1)`, cast to `ℝ`. -/
lemma L_succ (k : ℕ) :
    L (k + 1) = 2 * (k + 1) * L k ^ (3 * k + 5) + 2 +
      ((3 * k + 5)! : ℝ) * (k + 2) ^ (3 * k + 5) := by
  simp only [L, lam]
  push_cast
  ring

/-- At every point, one of the derivatives of orders `3k + 4`, `3k + 5` is at least
`(3k + 5)! (k + 2) ^ (3k + 5)`. -/
lemma sum_abs_iteratedDeriv_F_ge (k : ℕ) (x : ℝ) :
    ((3 * k + 5)! : ℝ) * (k + 2) ^ (3 * k + 5) ≤
      |iteratedDeriv (3 * k + 4) F x| + |iteratedDeriv (3 * k + 5) F x| := by
  have h4 := abs_iteratedDeriv_F_ge (3 * k + 4) k (by omega) x
  have h5 := abs_iteratedDeriv_F_ge (3 * k + 5) k (by omega) x
  have hdom := L_le_abs_iteratedDeriv_u_add_abs (k + 1) x
  rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring, show 3 * (k + 1) + 2 = 3 * k + 5 by ring] at hdom
  linarith [L_succ k]

/- ### Cauchy bounds -/

/-- For `0 < ρ ≤ 1` and `0 ≤ C`, the Cauchy bound `C n! / ρⁿ` is monotone in the order `n`. -/
lemma mul_factorial_div_pow_le_mul_factorial_div_pow {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {m n : ℕ} (hmn : m ≤ n) : C * m ! / ρ ^ m ≤ C * n ! / ρ ^ n := by
  have hf : (m ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hmn
  have hpow : ρ ^ n ≤ ρ ^ m := pow_le_pow_of_le_one hρ.le hρ1 hmn
  gcongr

/-- If `2 ≤ a ρ` and `2 C ≤ n`, then `n! aⁿ` beats twice the Cauchy bound `C n! / ρⁿ`. -/
lemma two_mul_mul_factorial_div_pow_lt {C ρ a : ℝ} {n : ℕ} (hρ : 0 < ρ) (ha : 2 ≤ a * ρ)
    (hC : 2 * C ≤ n) : 2 * C * n ! / ρ ^ n < n ! * a ^ n := by
  have hn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ n ≤ (a * ρ) ^ n := pow_le_pow_left₀ (by norm_num) ha n
  have hNf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_lt_iff₀ (pow_pos hρ n), mul_assoc (n ! : ℝ), ← mul_pow, mul_comm (2 * C)]
  exact mul_lt_mul_of_pos_left (by linarith) hNf

/-- For `0 < ρ`, some natural number `k` satisfies both `2 ≤ (k + 2) ρ` and `C ≤ k`. -/
lemma exists_nat_two_le_add_two_mul_and_le {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ) :
    ∃ k : ℕ, 2 ≤ ((k : ℝ) + 2) * ρ ∧ C ≤ k := by
  refine ⟨⌈2 / ρ⌉₊ + ⌈C⌉₊, ?_, (Nat.le_ceil C).trans (by simp)⟩
  have h : 2 / ρ ≤ ((⌈2 / ρ⌉₊ + ⌈C⌉₊ : ℕ) : ℝ) := (Nat.le_ceil (2 / ρ)).trans (by simp)
  rw [div_le_iff₀ hρ] at h
  nlinarith

/-- The derivatives of `F` beat every Cauchy bound, at every point. -/
lemma exists_large_iteratedDeriv (x : ℝ) {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ n, C * n ! / ρ ^ n < |iteratedDeriv n F x| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk1, hk2⟩ := exists_nat_two_le_add_two_mul_and_le hρ C
  have b4 := (hcon (3 * k + 4)).trans
    (mul_factorial_div_pow_le_mul_factorial_div_pow hC.le hρ hρ1 (by omega : 3 * k + 4 ≤ 3 * k + 5))
  have hlt := two_mul_mul_factorial_div_pow_lt (C := C) (n := 3 * k + 5) hρ hk1
    (by push_cast; linarith)
  have h2 : 2 * C * (3 * k + 5)! / ρ ^ (3 * k + 5) =
      C * (3 * k + 5)! / ρ ^ (3 * k + 5) + C * (3 * k + 5)! / ρ ^ (3 * k + 5) := by ring
  linarith [sum_abs_iteratedDeriv_F_ge k x, hcon (3 * k + 5)]

end Real.SmoothNowhereAnalytic

namespace Real

open SmoothNowhereAnalytic in
/-- A smooth function whose derivatives beat every Cauchy bound `C n! / ρⁿ` at every point. -/
theorem exists_contDiff_forall_lt_abs_iteratedDeriv :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x C ρ : ℝ, 0 < C → 0 < ρ → ρ ≤ 1 →
      ∃ n, C * n ! / ρ ^ n < |iteratedDeriv n F x| :=
  ⟨F, contDiff_F, fun x _ _ hC hρ hρ1 ↦ exists_large_iteratedDeriv x hC hρ hρ1⟩

/-- **A smooth function that is analytic nowhere.** -/
theorem exists_contDiff_forall_not_analyticAt :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x, ¬ AnalyticAt ℝ F x := by
  obtain ⟨F, hF, hlarge⟩ := exists_contDiff_forall_lt_abs_iteratedDeriv
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨C, ρ, hC, hρ, hρ1, hb⟩ := hx.exists_norm_iteratedDeriv_le
  obtain ⟨n, hn⟩ := hlarge x C ρ hC hρ hρ1
  exact (hb n).not_gt (by rwa [Real.norm_eq_abs])

end Real
