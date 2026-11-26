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
import Funktor.Goose.Trace

/-!
# Bounds on Davie's vectors (step D7 of `Funktor/Goose/PLAN.md`)

`‖Φⁿ_g(γ)‖ ≤ 6 · 2⁻ⁿ · μₙ₊₁` for every row `γ`, and `Φⁿ_g` vanishes outside the levels
`n - 1, n, n + 1`.

* level `n + 1` and level `n - 1`: the sign lemma (D4);
* level `n`: `Φⁿ_g⟨n, u⟩ = 3 · 2^{-n-1} ([y₁ = 0] ∑_S ∏ᵢ e2(Sᵢ y₂ᵢ) − ∑_S σ_S(y))`, `y = u - g`,
  which vanishes when `y₁ = 0` and is controlled by the partition lemma (D3) otherwise.
-/

namespace Funktor.Goose

open Finset ComplexConjugate

noncomputable section

lemma mu_mono (n : ℕ) : mu n ≤ mu (n + 1) := by
  unfold mu
  apply Real.sqrt_le_sqrt
  push_cast
  have h : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
  have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (n + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

lemma norm_cc (n : ℕ) : ‖cc n‖ = ((2 : ℝ) ^ n)⁻¹ := by
  simp [cc]

lemma cc_succ (n : ℕ) : cc n = 2 * cc (n + 1) := by
  simp only [cc, pow_succ]; field_simp

/-! ### Levels `n + 1` and `n - 1` -/

lemma phi_succ_level (n : ℕ) (g : G n) (u : G (n + 1)) :
    phi n g ⟨n + 1, u⟩ = cc (n + 1) *
      ∑ S' : V (n + 1), conj (tau n S' g) * (sgn (n + 1) S' * sig (n + 1) S' u) := by
  have h0 : ∀ S : V n, evec n S ⟨n + 1, u⟩ = 0 := fun S ↦ evec_other S u (by omega) (by omega)
  simp [phi, Finset.sum_apply, h0, evec_self]

lemma norm_phi_succ_level (n : ℕ) (g : G n) (u : G (n + 1)) :
    ‖phi n g ⟨n + 1, u⟩‖ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * (2 * mu (n + 1)) := by
  rw [phi_succ_level, norm_mul, norm_cc]
  gcongr
  have key := eps_spec n u g
  have : ∑ S' : V (n + 1), conj (tau n S' g) * (sgn (n + 1) S' * sig (n + 1) S' u) =
      conj (∑ S' : V (n + 1), (conj (pair (sigIdx (aa (n + 1)) S') u) *
        pair (tauIdx (aa n) S') g) * e2 (eps (n + 1) S')) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    simp only [map_mul, Complex.conj_conj, conj_e2, tau, sig, sgn]
    ring
  rw [this, Complex.norm_conj]
  exact key

lemma phi_prev_level (k : ℕ) (g : G (k + 1)) (u : G k) :
    phi (k + 1) g ⟨k, u⟩ = -(cc (k + 1) *
      ∑ S : V (k + 1), conj (sgn (k + 1) S * sig (k + 1) S g) * tau k S u) := by
  have h0 : ∀ S'' : V (k + 2), evec (k + 2) S'' ⟨k, u⟩ = 0 :=
    fun S'' ↦ evec_other S'' u (by omega) (by omega)
  simp [phi, Finset.sum_apply, h0, evec_succ_prev]

lemma norm_phi_prev_level (k : ℕ) (g : G (k + 1)) (u : G k) :
    ‖phi (k + 1) g ⟨k, u⟩‖ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * (2 * mu (k + 1)) := by
  rw [phi_prev_level, norm_neg, norm_mul, norm_cc]
  gcongr
  have key := eps_spec k g u
  have : ∑ S : V (k + 1), conj (sgn (k + 1) S * sig (k + 1) S g) * tau k S u =
      ∑ S : V (k + 1), (conj (pair (sigIdx (aa (k + 1)) S) g) *
        pair (tauIdx (aa k) S) u) * e2 (eps (k + 1) S) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [map_mul, tau, sig, sgn, conj_e2]
    ring
  rw [this]
  exact key

/-! ### Other levels -/

lemma phi_other_level (n m : ℕ) (g : G n) (u : G m) (h1 : m ≠ n) (h2 : m ≠ n + 1)
    (h3 : m + 1 ≠ n) : phi n g ⟨m, u⟩ = 0 := by
  have e1 : ∀ S' : V (n + 1), evec (n + 1) S' ⟨m, u⟩ = 0 :=
    fun S' ↦ evec_other S' u h2 (by omega)
  have e2' : ∀ S : V n, evec n S ⟨m, u⟩ = 0 := fun S ↦ evec_other S u h1 h3
  simp [phi, Finset.sum_apply, e1, e2']

/-! ### Level `n` -/

lemma pair_sub_right {n : ℕ} (x u g : G n) : pair x (u - g) = pair x u * conj (pair x g) := by
  rw [pair_comm x (u - g), pair_sub_left, pair_comm u x, pair_comm g x]

lemma sum_zmod3 (f : ZMod 3 → ℂ) (a : ZMod 3) : ∑ c, f c = f a + f (a + 1) + f (a + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft a) f]
  simp only [Equiv.coe_addLeft]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

lemma bit_zero : bit 0 = 0 := by decide

lemma bit_one : bit 1 = 1 := by decide

lemma sum_bit (f : ZMod 3 → ℂ) (a : ZMod 3) :
    ∑ b : ZMod 2, f (a + 1 + bit b) = ∑ c, f c - f a := by
  rw [sum_zmod3 f a, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, bit_zero, bit_one, add_zero, add_assoc]
  ring_nf

lemma sum_tau_eq (n : ℕ) (y : G n) :
    ∑ S' : V (n + 1), pair (tauIdx (aa n) S') y =
      ∑ S : V n, ((∑ c : ZMod 3, pair ((c, S) : G n) y) - pair (sigIdx (aa n) S) y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ ZMod 2), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have : ∀ b : ZMod 2, tauIdx (aa n) ((Fin.consEquiv fun _ : Fin (n + 1) ↦ ZMod 2) (b, S)) =
      ((aa n S + 1 + bit b, S) : G n) := by
    intro b; simp [tauIdx, Fin.consEquiv]
  simp_rw [this]
  exact sum_bit (fun c ↦ pair ((c, S) : G n) y) (aa n S)

lemma sum_pair_fst {n : ℕ} (S : V n) (y : G n) :
    ∑ c : ZMod 3, pair ((c, S) : G n) y = (if y.1 = 0 then 3 else 0) * ∏ i, e2 (S i * y.2 i) := by
  unfold pair
  simp only
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [mul_comm _ y.1]
  rw [sum_e3]

lemma phi_same_level (n : ℕ) (g u : G n) :
    phi n g ⟨n, u⟩ = cc (n + 1) * ((if (u - g).1 = 0 then 3 else 0) *
      ∑ S : V n, ∏ i, e2 (S i * (u - g).2 i) - 3 * ∑ S : V n, pair (sigIdx (aa n) S) (u - g)) := by
  have h1 : ∀ S' : V (n + 1), conj (tau n S' g) • evec (n + 1) S' ⟨n, u⟩ =
      pair (tauIdx (aa n) S') (u - g) := by
    intro S'; rw [evec_succ_prev, smul_eq_mul, pair_sub_right]; simp only [tau]; ring
  have h2 : ∀ S : V n, conj (sgn n S * sig n S g) • evec n S ⟨n, u⟩ =
      pair (sigIdx (aa n) S) (u - g) := by
    intro S
    rw [evec_self, smul_eq_mul, pair_sub_right, map_mul, conj_sgn]
    have := sgn_mul_self n S
    simp only [sig]
    linear_combination (conj (pair (sigIdx (aa n) S) g) * pair (sigIdx (aa n) S) u) * this
  simp only [phi, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp only [← smul_eq_mul (a := conj (tau n _ g)), ← smul_eq_mul (a := conj (sgn n _ * _)), h1, h2]
  rw [sum_tau_eq, Finset.sum_sub_distrib]
  simp_rw [sum_pair_fst]
  rw [← Finset.mul_sum, cc_succ n]
  ring

lemma norm_phi_same_level (n : ℕ) (g u : G n) :
    ‖phi n g ⟨n, u⟩‖ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * (3 * (2 * mu n)) := by
  rw [phi_same_level, norm_mul, norm_cc]
  gcongr
  set y := u - g
  by_cases hy : y.1 = 0
  · have : ∀ S : V n, pair (sigIdx (aa n) S) y = ∏ i, e2 (S i * y.2 i) := by
      intro S; simp [pair, sigIdx, hy]
    simp only [hy, if_true, this]
    simp only [sub_self, norm_zero]
    have := mu_nonneg n
    linarith
  · simp only [hy, if_false, zero_mul, zero_sub, norm_neg, norm_mul]
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h3]
    gcongr
    have key := aa_spec n y.2
    have hy' : y.1 = 1 ∨ y.1 = 2 := by
      have : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
      exact this _ hy
    rcases hy' with h | h
    · have : ∑ S : V n, pair (sigIdx (aa n) S) y =
          ∑ S : V n, (∏ i, e2 (S i * y.2 i)) * e3 (aa n S) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp [pair, sigIdx, h, mul_comm]
      rw [this]; exact key
    · have : ∑ S : V n, pair (sigIdx (aa n) S) y =
          conj (∑ S : V n, (∏ i, e2 (S i * y.2 i)) * e3 (aa n S)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have e1 : e3 (aa n S * 2) = conj (e3 (aa n S)) := by
          rw [show aa n S * 2 = -(aa n S) by
            have : (2 : ZMod 3) = -1 := by decide
            rw [this, mul_neg_one]]
          exact stdAddChar_neg _
        simp only [pair, sigIdx, h, e1, map_mul, map_prod, conj_e2]
        ring
      rw [this, Complex.norm_conj]; exact key

/-! ### The uniform bound -/

/-- **D7.** `‖Φⁿ_g(γ)‖ ≤ 6 · 2⁻ⁿ · μₙ₊₁`. -/
theorem norm_phi_le (n : ℕ) (g : G n) (γ : Γ) :
    ‖phi n g γ‖ ≤ 6 * ((2 : ℝ) ^ n)⁻¹ * mu (n + 1) := by
  obtain ⟨m, u⟩ := γ
  have hmu := mu_mono n
  have hmu0 := mu_nonneg n
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by rw [pow_succ]; field_simp
  by_cases h1 : m = n
  · subst h1
    refine (norm_phi_same_level m g u).trans ?_
    rw [hinv]
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
    nlinarith
  by_cases h2 : m = n + 1
  · subst h2
    refine (norm_phi_succ_level n g u).trans ?_
    rw [hinv]
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
    have := mu_nonneg (n + 1)
    nlinarith
  by_cases h3 : m + 1 = n
  · subst h3
    refine (norm_phi_prev_level m g u).trans ?_
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by positivity
    have := mu_mono (m + 1)
    have := mu_nonneg (m + 1)
    nlinarith
  rw [phi_other_level n m g u h1 h2 h3, norm_zero]
  have := mu_nonneg (n + 1)
  positivity

end

end Funktor.Goose
