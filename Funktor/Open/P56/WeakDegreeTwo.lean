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
import Funktor.Open.P56.Weak

/-!
# Scottish Book Problem 56: the weak property for degree two, in any normed space

Let `F` be a functional of degree two on a real normed space and
`b u v = F (u + v) - F u - F v + F 0`. Then `b` is symmetric and biadditive, and
`F (y + u + v) - F (y + u) - F (y + v) + F y = b u v` for all `y`.

* If `b` is unbounded on small pairs, we take pairs `uₖ, vₖ → 0` with `|b uₖ vₖ| > k` and the
  sequence `0, uₖ, vₖ, uₖ + vₖ` (`k = 0, 1, …`). For every `y` one of the four values of
  `F (· + y)` on the `k`-th block is larger than `k / 4`.
* Otherwise `x ↦ b x x` is continuous, `F - b x x / 2 - F 0` is a discontinuous additive
  functional, and we argue as in the case of degree one.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem third_difference' {F : E → ℝ} (hF : IsOfDegree F 2) (x h : E) :
    F (x + (3 : ℝ) • h) - 3 * F (x + (2 : ℝ) • h) + 3 * F (x + h) - F x = 0 := by
  obtain ⟨a, ha⟩ := hF x h
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  simp only [Rat.cast_zero, zero_smul, add_zero, Rat.cast_one, one_smul, Rat.cast_ofNat,
    Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  simp
  ring

theorem T_at {F : E → ℝ}
    (T : ∀ x h : E, F (x + (3 : ℝ) • h) - 3 * F (x + (2 : ℝ) • h) + 3 * F (x + h) - F x = 0)
    {X b P3 P2 P1 : E} (e3 : X + (3 : ℝ) • b = P3) (e2 : X + (2 : ℝ) • b = P2)
    (e1 : X + b = P1) : F P3 - 3 * F P2 + 3 * F P1 - F X = 0 := by
  rw [← e3, ← e2, ← e1]
  exact T X b

/-- The mixed third difference vanishes (Fréchet–Djoković identity for `n = 3`). -/
theorem mixed_third_difference' {F : E → ℝ}
    (T : ∀ x h : E, F (x + (3 : ℝ) • h) - 3 * F (x + (2 : ℝ) • h) + 3 * F (x + h) - F x = 0)
    (x h₁ h₂ h₃ : E) :
    F (x + h₁ + h₂ + h₃) - F (x + h₁ + h₂) - F (x + h₁ + h₃) - F (x + h₂ + h₃) +
      F (x + h₁) + F (x + h₂) + F (x + h₃) - F x = 0 := by
  have t100 : F (x - (2 : ℝ) • h₁) - 3 * F (x - h₁) + 3 * F x - F (x + h₁) = 0 :=
    T_at T (b := -h₁) (by module) (by module) (by module)
  have t010 : F (x - (1 / 2 : ℝ) • h₂) - 3 * F x + 3 * F (x + (1 / 2 : ℝ) • h₂) -
      F (x + h₂) = 0 :=
    T_at T (b := -((1 / 2 : ℝ) • h₂)) (by module) (by module) (by module)
  have t001 : F x - 3 * F (x + (1 / 3 : ℝ) • h₃) + 3 * F (x + (2 / 3 : ℝ) • h₃) -
      F (x + h₃) = 0 :=
    T_at T (b := -((1 / 3 : ℝ) • h₃)) (by module) (by module) (by module)
  have t110 : F (x - (2 : ℝ) • h₁ - (1 / 2 : ℝ) • h₂) - 3 * F (x - h₁) +
      3 * F (x + (1 / 2 : ℝ) • h₂) - F (x + h₁ + h₂) = 0 :=
    T_at T (b := -h₁ - (1 / 2 : ℝ) • h₂) (by module) (by module) (by module)
  have t101 : F (x - (2 : ℝ) • h₁) - 3 * F (x - h₁ + (1 / 3 : ℝ) • h₃) +
      3 * F (x + (2 / 3 : ℝ) • h₃) - F (x + h₁ + h₃) = 0 :=
    T_at T (b := -h₁ - (1 / 3 : ℝ) • h₃) (by module) (by module) (by module)
  have t011 : F (x - (1 / 2 : ℝ) • h₂) - 3 * F (x + (1 / 3 : ℝ) • h₃) +
      3 * F (x + (1 / 2 : ℝ) • h₂ + (2 / 3 : ℝ) • h₃) - F (x + h₂ + h₃) = 0 :=
    T_at T (b := -((1 / 2 : ℝ) • h₂) - (1 / 3 : ℝ) • h₃) (by module) (by module) (by module)
  have t111 : F (x - (2 : ℝ) • h₁ - (1 / 2 : ℝ) • h₂) - 3 * F (x - h₁ + (1 / 3 : ℝ) • h₃) +
      3 * F (x + (1 / 2 : ℝ) • h₂ + (2 / 3 : ℝ) • h₃) - F (x + h₁ + h₂ + h₃) = 0 :=
    T_at T (b := -h₁ - (1 / 2 : ℝ) • h₂ - (1 / 3 : ℝ) • h₃) (by module) (by module) (by module)
  linarith

omit [NormedSpace ℝ E] in
/-- Case 1: `b` is unbounded on small pairs. -/
theorem weak_of_unbounded {F : E → ℝ} (b : E → E → ℝ)
    (hdiff : ∀ y u v, F (y + u + v) - F (y + u) - F (y + v) + F y = b u v)
    (hunb : ∀ ε > 0, ∀ M : ℝ, ∃ u v, ‖u‖ < ε ∧ ‖v‖ < ε ∧ M < |b u v|) :
    HasWeakBlowUpSequence F := by
  have key : ∀ k : ℕ, ∃ u v, ‖u‖ < 1 / ((k : ℝ) + 1) ∧ ‖v‖ < 1 / ((k : ℝ) + 1) ∧
      (k : ℝ) < |b u v| := fun k ↦ hunb _ (by positivity) k
  choose u v hu hv hb using key
  let x : ℕ → E := fun n ↦
    if n % 4 = 0 then 0 else if n % 4 = 1 then u (n / 4) else if n % 4 = 2 then v (n / 4)
    else u (n / 4) + v (n / 4)
  have hxnorm : ∀ n, ‖x n‖ ≤ 2 / (((n / 4 : ℕ) : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (((n / 4 : ℕ) : ℝ) + 1) := by positivity
    have e : (2 : ℝ) / (((n / 4 : ℕ) : ℝ) + 1) = 2 * (1 / (((n / 4 : ℕ) : ℝ) + 1)) := by ring
    rw [e]
    simp only [x]
    split_ifs
    · rw [norm_zero]; linarith
    · linarith [hu (n / 4)]
    · linarith [hv (n / 4)]
    · exact (norm_add_le _ _).trans (by linarith [hu (n / 4), hv (n / 4)])
  refine ⟨x, ?_, fun y C ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨4 * K, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hK' : K ≤ n / 4 := by omega
    have hK'' : (K : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hK'
    have h1 : 2 / (((n / 4 : ℕ) : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    exact (hxnorm n).trans_lt h1
  · rw [Filter.frequently_atTop]
    intro N
    by_contra hall
    push Not at hall
    obtain ⟨k, hkN, hkC⟩ : ∃ k : ℕ, N ≤ k ∧ 4 * |C| ≤ (k : ℝ) := by
      refine ⟨max N ⌈4 * |C|⌉₊, le_max_left _ _, ?_⟩
      have h1 : 4 * |C| ≤ (⌈4 * |C|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈4 * |C|⌉₊ : ℕ) : ℝ) ≤ ((max N ⌈4 * |C|⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    have x0 : x (4 * k) = 0 := by
      have h : (4 * k) % 4 = 0 := by omega
      simp [x, h]
    have x1 : x (4 * k + 1) = u k := by
      have h : (4 * k + 1) % 4 = 1 := by omega
      have h' : (4 * k + 1) / 4 = k := by omega
      simp [x, h, h']
    have x2 : x (4 * k + 2) = v k := by
      have h : (4 * k + 2) % 4 = 2 := by omega
      have h' : (4 * k + 2) / 4 = k := by omega
      simp [x, h, h']
    have x3 : x (4 * k + 3) = u k + v k := by
      have h : (4 * k + 3) % 4 = 3 := by omega
      have h' : (4 * k + 3) / 4 = k := by omega
      simp [x, h, h']
    have a0 := hall (4 * k) (by omega)
    have a1 := hall (4 * k + 1) (by omega)
    have a2 := hall (4 * k + 2) (by omega)
    have a3 := hall (4 * k + 3) (by omega)
    rw [x0, zero_add] at a0
    rw [x1, add_comm] at a1
    rw [x2, add_comm] at a2
    rw [x3, add_comm, ← add_assoc] at a3
    have hd := hdiff y (u k) (v k)
    have hbk := hb k
    rw [← hd] at hbk
    have t1 : |F (y + u k + v k) - F (y + u k) - F (y + v k) + F y| ≤
        |F (y + u k + v k)| + |F (y + u k)| + |F (y + v k)| + |F y| := by
      have s1 := abs_add_le (F (y + u k + v k) - F (y + u k) - F (y + v k)) (F y)
      have s2 := abs_sub (F (y + u k + v k) - F (y + u k)) (F (y + v k))
      have s3 := abs_sub (F (y + u k + v k)) (F (y + u k))
      linarith
    have hC : C ≤ |C| := le_abs_self C
    linarith

/-- Case 2: `b` is bounded on small pairs; then `x ↦ b x x` is continuous. -/
theorem continuous_diag_of_bounded (b : E → E → ℝ) (hsymm : ∀ u v, b u v = b v u)
    (hadd : ∀ u u' v, b (u + u') v = b u v + b u' v) {ε M : ℝ} (hε : 0 < ε)
    (hbd : ∀ u v, ‖u‖ < ε → ‖v‖ < ε → |b u v| ≤ M) : Continuous fun x ↦ b x x := by
  have hM : 0 ≤ M := by
    have := hbd 0 0 (by simpa using hε) (by simpa using hε)
    exact (abs_nonneg _).trans this
  have hnsmul : ∀ (K : ℕ) (z w : E), b (K • z) w = K * b z w := by
    intro K z w
    have h := map_nsmul (AddMonoidHom.mk' (fun u ↦ b u w) fun u u' ↦ hadd u u' w) K z
    simpa [nsmul_eq_mul] using h
  have hnsmul' : ∀ (K : ℕ) (z w : E), b z (K • w) = K * b z w := by
    intro K z w
    rw [hsymm, hnsmul, hsymm]
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro η hη
  -- `x₀ = K • z` with `‖z‖ < ε`
  obtain ⟨K, hK⟩ := exists_nat_gt (‖x₀‖ / ε)
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (by positivity) hK
  have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
  obtain ⟨z, hz⟩ : ∃ z : E, z = (K : ℝ)⁻¹ • x₀ := ⟨_, rfl⟩
  have hzx : x₀ = K • z := by
    rw [hz, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hK0, one_smul]
  have hznorm : ‖z‖ < ε := by
    rw [hz, norm_smul, norm_inv, Real.norm_of_nonneg hKpos.le, inv_mul_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hε] at hK
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * K * M + M) / η)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  refine ⟨ε / N, by positivity, fun y hy ↦ ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : E, h = y - x₀ := ⟨_, rfl⟩
  have hy' : y = x₀ + h := by rw [hh]; abel
  have hhnorm : ‖h‖ < ε / N := by rw [hh, ← dist_eq_norm]; exact hy
  have hNh : ‖N • h‖ < ε := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg hNpos.le]
    rw [lt_div_iff₀ hNpos] at hhnorm
    linarith
  have e1 : (N : ℝ) * b z h = b z (N • h) := (hnsmul' N z h).symm
  have b1 : |b z h| ≤ M / N := by
    rw [le_div_iff₀ hNpos]
    have := hbd z (N • h) hznorm hNh
    rw [← e1, abs_mul, abs_of_pos hNpos] at this
    linarith
  have e2 : (N : ℝ) * ((N : ℝ) * b h h) = b (N • h) (N • h) := by
    rw [hnsmul, hnsmul']
  have b2 : |b h h| ≤ M / N := by
    have := hbd (N • h) (N • h) hNh hNh
    rw [← e2, abs_mul, abs_mul, abs_of_pos hNpos] at this
    rw [le_div_iff₀ hNpos]
    have hN1 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · rw [h0] at hNpos; simp at hNpos
        · exact h0
      exact_mod_cast this
    nlinarith [abs_nonneg (b h h)]
  have e3a : b (x₀ + h) (x₀ + h) = b x₀ x₀ + 2 * b x₀ h + b h h := by
    rw [hadd, hsymm x₀ (x₀ + h), hsymm h (x₀ + h), hadd, hadd, hsymm h x₀]
    ring
  have e3b : b x₀ h = K * b z h := by
    conv_lhs => rw [hzx]
    exact hnsmul K z h
  have e3 : b (x₀ + h) (x₀ + h) - b x₀ x₀ = 2 * (K * b z h) + b h h := by
    rw [e3a, e3b]
    ring
  rw [Real.dist_eq, hy', e3]
  have t1 : |2 * (K * b z h) + b h h| ≤ 2 * (K * |b z h|) + |b h h| := by
    have := abs_add_le (2 * (K * b z h)) (b h h)
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hKpos] at this
    exact this
  have t2 : 2 * (K * |b z h|) + |b h h| ≤ (2 * K * M + M) / N := by
    have := mul_le_mul_of_nonneg_left b1 hKpos.le
    have e : (2 * K * M + M) / N = 2 * (K * (M / N)) + M / N := by ring
    rw [e]
    linarith
  have t3 : (2 * K * M + M) / N < η := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN
    linarith
  linarith

/-- Scottish Book Problem 56, the weak property for `m = 2`, as stated in
`FormalConjectures/ScottishBook/56.lean`. -/
theorem weak_degree_two : type_of% scottish_book_56.variants.weak_degree_two := by
  intro E _ _ F hF hcont
  have M3 := mixed_third_difference' (third_difference' hF)
  obtain ⟨b, hb⟩ : ∃ b : E → E → ℝ, ∀ u v, b u v = F (u + v) - F u - F v + F 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hsymm : ∀ u v, b u v = b v u := fun u v ↦ by rw [hb, hb, add_comm u v]; ring
  have hadd : ∀ u u' v, b (u + u') v = b u v + b u' v := by
    intro u u' v
    have h := M3 0 u u' v
    simp only [zero_add] at h
    rw [hb, hb, hb]
    linarith
  have hdiff : ∀ y u v, F (y + u + v) - F (y + u) - F (y + v) + F y = b u v := by
    intro y u v
    have h := M3 0 y u v
    simp only [zero_add] at h
    rw [hb]
    linarith
  by_cases hunb : ∀ ε > 0, ∀ M : ℝ, ∃ u v, ‖u‖ < ε ∧ ‖v‖ < ε ∧ M < |b u v|
  · exact weak_of_unbounded b hdiff hunb
  · push Not at hunb
    obtain ⟨ε, hε, M, hbd⟩ := hunb
    have hQ := continuous_diag_of_bounded b hsymm hadd hε hbd
    -- the additive part
    have hGadd : ∀ x y, F (x + y) - b (x + y) (x + y) / 2 - F 0 =
        (F x - b x x / 2 - F 0) + (F y - b y y / 2 - F 0) := by
      intro x y
      have e : b (x + y) (x + y) = b x x + 2 * b x y + b y y := by
        rw [hadd, hsymm x (x + y), hsymm y (x + y), hadd, hadd, hsymm y x]
        ring
      rw [e, hb x y]
      ring
    set G : E →+ ℝ := AddMonoidHom.mk' (fun x ↦ F x - b x x / 2 - F 0) hGadd with hG
    have hGF : ∀ x, F x = F 0 + G x + b x x / 2 := fun x ↦ by
      rw [hG]; simp
    have hGcont : ¬ Continuous G := by
      intro h
      apply hcont
      have : F = fun x ↦ F 0 + G x + b x x / 2 := funext hGF
      rw [this]
      exact (continuous_const.add h).add (hQ.div_const 2)
    have key : ∀ n : ℕ, ∃ x : E, ‖x‖ < 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < |G x| := by
      intro n
      have hball : Metric.ball (0 : E) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (0 : E) :=
        Metric.ball_mem_nhds 0 (by positivity)
      have hnb : ¬ Bornology.IsBounded (G '' Metric.ball (0 : E) (1 / ((n : ℝ) + 1))) :=
        fun hb ↦ hGcont (G.continuous_of_isBounded_nhds_zero hball hb)
      rw [isBounded_iff_forall_norm_le] at hnb
      push Not at hnb
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hnb n
      exact ⟨x, by simpa using hx, by simpa using hlt⟩
    choose x hx hGx using key
    have hx0 : Tendsto x atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n ↦ (hx n).le)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    apply weak_of_strong
    refine ⟨x, hx0, fun y ↦ ?_⟩
    have hlim : Tendsto (fun n ↦ b (x n + y) (x n + y)) atTop (𝓝 (b y y)) := by
      have h1 : Tendsto (fun n ↦ x n + y) atTop (𝓝 (0 + y)) := hx0.add_const y
      rw [zero_add] at h1
      exact (hQ.tendsto y).comp h1
    have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) - (|F 0 + G y| + (|b y y| + 1) / 2) ≤ |F (x n + y)| := by
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds (b y y) one_pos)] with n hn
      rw [Real.dist_eq] at hn
      have h1 : |b (x n + y) (x n + y)| ≤ |b y y| + 1 := by
        have := abs_sub_abs_le_abs_sub (b (x n + y) (x n + y)) (b y y)
        linarith
      have e : F (x n + y) = G (x n) + ((F 0 + G y) + b (x n + y) (x n + y) / 2) := by
        rw [hGF, map_add]
        ring
      rw [e]
      have h2 := abs_sub_abs_le_abs_sub (G (x n)) (-((F 0 + G y) + b (x n + y) (x n + y) / 2))
      rw [sub_neg_eq_add, abs_neg] at h2
      have h3 := abs_add_le (F 0 + G y) (b (x n + y) (x n + y) / 2)
      have h4 : |b (x n + y) (x n + y) / 2| = |b (x n + y) (x n + y)| / 2 := by
        rw [abs_div, abs_two]
      linarith [hGx n]
    exact tendsto_atTop_mono' atTop hev
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

end Funktor.Open.P56

#print axioms Funktor.Open.P56.weak_degree_two
