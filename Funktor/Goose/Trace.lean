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
import Funktor.Goose.Vectors

/-!
# The telescoping identity (steps D5 and D8 of `Funktor/Goose/PLAN.md`)

* `phi n g` (`g : G n`): Davie's vector
  `Φⁿ_g = 2^{-n-1} ∑_{S'} conj τⁿ_{S'}(g) eⁿ⁺¹_{S'} − 2^{-n} ∑_S conj (±σⁿ_S(g)) eⁿ_S`.
* `LL n x = |Gₙ|⁻¹ ∑_g x⟨n, g⟩ Φⁿ_g`, a linear map; on Davie's vectors it acts by
  `LL n eⁿ⁺¹ = 2^{-n-1} eⁿ⁺¹`, `LL n eⁿ = −2^{-n} eⁿ`, and `0` on the other levels.
* `EE K x = α⁰(x) e⁰ + ∑_{m < K} LL m x` vanishes on every `eᵏ_S` once `K` is large: this is
  the telescoping identity behind (Z). Also `Φⁿ_g⟨n, g⟩ = 0`, behind (T).
-/

namespace Funktor.Goose

open Finset ComplexConjugate

noncomputable section

/-- `2⁻ⁿ` as a complex number. -/
def cc (n : ℕ) : ℂ := ((2 : ℂ) ^ n)⁻¹

/-- Davie's vector `Φⁿ_g`. -/
def phi (n : ℕ) (g : G n) : Γ → ℂ :=
  cc (n + 1) • ∑ S' : V (n + 1), conj (tau n S' g) • evec (n + 1) S' -
    cc n • ∑ S : V n, conj (sgn n S * sig n S g) • evec n S

/-! ### Linear maps -/

/-- `alp` as a linear functional. -/
def alpL (n : ℕ) (S : V n) : (Γ → ℂ) →ₗ[ℂ] ℂ where
  toFun := alp n S
  map_add' := alp_add n S
  map_smul' := alp_smul n S

/-- `alq` as a linear functional. -/
def alqL (n : ℕ) (S' : V (n + 1)) : (Γ → ℂ) →ₗ[ℂ] ℂ where
  toFun := alq n S'
  map_add' := alq_add n S'
  map_smul' := alq_smul n S'

/-- `x ↦ |Gₙ|⁻¹ ∑_g x⟨n, g⟩ Φⁿ_g`. -/
def LL (n : ℕ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) where
  toFun x := invG n • ∑ g : G n, x ⟨n, g⟩ • phi n g
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
    exact Finset.sum_congr rfl fun g _ ↦ smul_comm _ _ _

lemma LL_eq (n : ℕ) (x : Γ → ℂ) :
    LL n x = cc (n + 1) • ∑ S' : V (n + 1), alq n S' x • evec (n + 1) S' -
      cc n • ∑ S : V n, alp n S x • evec n S := by
  funext γ
  simp only [LL, LinearMap.coe_mk, AddHom.coe_mk, phi, alp, alq, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma LL_evec_succ (n : ℕ) (T : V (n + 1)) :
    LL n (evec (n + 1) T) = cc (n + 1) • evec (n + 1) T := by
  rw [LL_eq]
  simp only [alq_evec_succ, alp_evec_succ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, smul_zero, sub_zero]

lemma LL_evec_self (n : ℕ) (S₀ : V n) : LL n (evec n S₀) = -(cc n • evec n S₀) := by
  rw [LL_eq]
  simp only [alq_evec_self, alp_evec_self, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, smul_zero, zero_sub]

lemma LL_evec_other (n k : ℕ) (S₀ : V k) (h1 : n ≠ k) (h2 : n + 1 ≠ k) :
    LL n (evec k S₀) = 0 := by
  rw [LL_eq]
  simp [alq_evec_other n k _ S₀ h1 h2, alp_evec_other n k _ S₀ h1 h2]

/-! ### The telescoping identity -/

/-- `x ↦ α⁰(x) e⁰ + ∑_{m < K} LL m x`. -/
def EE (K : ℕ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) :=
  (alpL 0 default).smulRight (evec 0 default) + ∑ m ∈ Finset.range K, LL m

lemma EE_apply (K : ℕ) (x : Γ → ℂ) :
    EE K x = alp 0 default x • evec 0 default + ∑ m ∈ Finset.range K, LL m x := by
  simp [EE, alpL, LinearMap.sum_apply]

lemma V0_eq_default (S : V 0) : S = default := Subsingleton.elim _ _

lemma EE_evec_zero (K : ℕ) (hK : 2 ≤ K) (S : V 0) : EE K (evec 0 S) = 0 := by
  rw [V0_eq_default S, EE_apply, alp_evec_self, if_pos rfl, one_smul]
  rw [Finset.sum_eq_single 0]
  · rw [LL_evec_self]; simp [cc]
  · intro m _ hm
    exact LL_evec_other m 0 _ hm (by omega)
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma EE_evec_succ (K k : ℕ) (hK : k + 3 ≤ K) (S : V (k + 1)) : EE K (evec (k + 1) S) = 0 := by
  rw [EE_apply]
  have h0 : alp 0 default (evec (k + 1) S) = 0 := by
    rcases k with _ | k
    · exact alp_evec_succ 0 default S
    · exact alp_evec_other 0 (k + 2) default S (by omega) (by omega)
  rw [h0, zero_smul, zero_add]
  rw [Finset.sum_eq_add k (k + 1) (by omega)]
  · rw [LL_evec_succ, LL_evec_self]; simp
  · intro m _ hm
    exact LL_evec_other m (k + 1) S (by omega) (by omega)
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The telescoping identity on `Φⁿ_g`. -/
lemma EE_phi (K n : ℕ) (hK : n + 4 ≤ K) (g : G n) : EE K (phi n g) = 0 := by
  unfold phi
  rw [map_sub, map_smul, map_smul, map_sum, map_sum]
  have h1 : ∀ S' : V (n + 1), EE K (conj (tau n S' g) • evec (n + 1) S') = 0 := by
    intro S'; rw [map_smul, EE_evec_succ K n (by omega), smul_zero]
  have h2 : ∀ S : V n, EE K (conj (sgn n S * sig n S g) • evec n S) = 0 := by
    intro S
    rw [map_smul]
    rcases n with _ | n
    · rw [EE_evec_zero K (by omega), smul_zero]
    · rw [EE_evec_succ K n (by omega), smul_zero]
  rw [Finset.sum_eq_zero fun S' _ ↦ h1 S', Finset.sum_eq_zero fun S _ ↦ h2 S]
  simp

/-! ### The diagonal of `Φ` -/

lemma conj_mul_self_pair {n : ℕ} (x u : G n) : conj (pair x u) * pair x u = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pair]; simp

lemma phi_self (n : ℕ) (g : G n) : phi n g ⟨n, g⟩ = 0 := by
  have h1 : ∀ S' : V (n + 1), conj (tau n S' g) * evec (n + 1) S' ⟨n, g⟩ = 1 := by
    intro S'; rw [evec_succ_prev]; exact conj_mul_self_pair _ _
  have h2 : ∀ S : V n, conj (sgn n S * sig n S g) * evec n S ⟨n, g⟩ = 1 := by
    intro S
    rw [evec_self, map_mul, conj_sgn]
    have e1 := conj_mul_self_pair (sigIdx (aa n) S) g
    have e2 := sgn_mul_self n S
    simp only [sig] at *
    calc sgn n S * conj (pair (sigIdx (aa n) S) g) * (sgn n S * pair (sigIdx (aa n) S) g)
        = (sgn n S * sgn n S) * (conj (pair (sigIdx (aa n) S) g) * pair (sigIdx (aa n) S) g) := by
          ring
      _ = 1 := by rw [e1, e2, one_mul]
  have s1 : (∑ S' : V (n + 1), conj (tau n S' g) • evec (n + 1) S') ⟨n, g⟩ = 2 ^ (n + 1) := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, h1, Finset.sum_const, Finset.card_univ, card_V,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  have s2 : (∑ S : V n, conj (sgn n S * sig n S g) • evec n S) ⟨n, g⟩ = 2 ^ n := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, h2, Finset.sum_const, Finset.card_univ, card_V,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  simp only [phi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s1, s2, cc]
  field_simp
  ring

end

end Funktor.Goose
