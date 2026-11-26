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
import Funktor.Goose.Davie

/-!
# Davie's vectors and functionals (steps D5 and D6 of `Funktor/Goose/PLAN.md`)

We fix the random choices of `Funktor.Goose.Davie` (`aa n`, `eps n`) and define, on the rows
`Γ = Σ m, G m`:

* `evec n S` (`S : V n`): `τⁿ⁻¹_S` on level `n - 1`, `±σⁿ_S` on level `n`, zero elsewhere;
* `alp n S x`: the coefficient of `evec n S`, read on level `n` (σ-form);
* `alq n S' x`: the coefficient of `evec (n+1) S'`, read on level `n` (τ-form);

and prove the biorthogonality relations between them.
-/

namespace Funktor.Goose

open Finset ComplexConjugate

noncomputable section

/-! ### The choices -/

/-- The partition at level `n` (D3). -/
def aa (n : ℕ) : V n → ZMod 3 := Classical.choose (exists_partition n)

lemma aa_spec (n : ℕ) (h : V n) :
    ‖∑ S : V n, (∏ i, e2 (S i * h i)) * e3 (aa n S)‖ ≤ 2 * mu n :=
  Classical.choose_spec (exists_partition n) h

/-- The signs (D4); trivial at level `0`. -/
def eps : (n : ℕ) → V n → ZMod 2
  | 0 => fun _ ↦ 0
  | n + 1 => Classical.choose (exists_signs n (aa n) (aa (n + 1)))

lemma eps_spec (n : ℕ) (g : G (n + 1)) (h : G n) :
    ‖∑ S' : V (n + 1), (conj (pair (sigIdx (aa (n + 1)) S') g) * pair (tauIdx (aa n) S') h) *
      e2 (eps (n + 1) S')‖ ≤ 2 * mu (n + 1) :=
  Classical.choose_spec (exists_signs n (aa n) (aa (n + 1))) g h

/-- The sign `±1` of `σⁿ_S` in `evec n S`. -/
def sgn (n : ℕ) (S : V n) : ℂ := e2 (eps n S)

lemma conj_e2 (r : ZMod 2) : conj (e2 r) = e2 r := by
  unfold e2; rw [← stdAddChar_neg, ZMod.neg_eq_self_mod_two]

lemma e2_mul_self (r : ZMod 2) : e2 r * e2 r = 1 := by
  rw [← AddChar.map_add_eq_mul, show r + r = 0 by fin_cases r <;> decide, AddChar.map_zero_eq_one]

lemma conj_sgn (n : ℕ) (S : V n) : conj (sgn n S) = sgn n S := conj_e2 _

lemma sgn_mul_self (n : ℕ) (S : V n) : sgn n S * sgn n S = 1 := e2_mul_self _

lemma norm_sgn (n : ℕ) (S : V n) : ‖sgn n S‖ = 1 := norm_e2 _

/-- `σⁿ_S`. -/
def sig (n : ℕ) (S : V n) : G n → ℂ := pair (sigIdx (aa n) S)

/-- `τⁿ_{S'}`. -/
def tau (n : ℕ) (S' : V (n + 1)) : G n → ℂ := pair (tauIdx (aa n) S')

/-! ### Index facts -/

lemma one_add_bit_ne_zero (b : ZMod 2) : (1 : ZMod 3) + bit b ≠ 0 := by
  fin_cases b <;> decide

lemma bit_injective : Function.Injective bit := by
  intro b c h; fin_cases b <;> fin_cases c <;> first | rfl | exact absurd h (by decide)

lemma tauIdx_ne_sigIdx {n : ℕ} (a : V n → ZMod 3) (S' : V (n + 1)) (S : V n) :
    tauIdx a S' ≠ sigIdx a S := by
  intro h
  simp only [tauIdx, sigIdx, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h2, add_assoc] at h1
  exact one_add_bit_ne_zero (S' 0) (by simpa using h1)

lemma tauIdx_injective {n : ℕ} (a : V n → ZMod 3) : Function.Injective (tauIdx a) := by
  intro S' T' h
  simp only [tauIdx, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h2] at h1
  have h0 : S' 0 = T' 0 := bit_injective (add_left_cancel h1)
  rw [← Fin.cons_self_tail S', ← Fin.cons_self_tail T', h0, h2]

lemma sigIdx_injective {n : ℕ} (a : V n → ZMod 3) : Function.Injective (sigIdx a) := by
  intro S T h
  simp only [sigIdx, Prod.mk.injEq] at h
  exact h.2

/-! ### Rows and vectors -/

/-- Rows: all levels together. -/
abbrev Γ := Σ m : ℕ, G m

/-- Davie's vector `eⁿ_S`. -/
def evec : (n : ℕ) → V n → Γ → ℂ
  | 0, S, ⟨m, u⟩ => if h : m = 0 then sgn 0 S * sig 0 S (h ▸ u) else 0
  | n + 1, S, ⟨m, u⟩ =>
      if h : m = n + 1 then sgn (n + 1) S * sig (n + 1) S (h ▸ u)
      else if h' : m = n then tau n S (h' ▸ u) else 0

@[simp] lemma evec_self (n : ℕ) (S : V n) (u : G n) :
    evec n S ⟨n, u⟩ = sgn n S * sig n S u := by
  cases n <;> simp [evec]

@[simp] lemma evec_succ_prev (n : ℕ) (S : V (n + 1)) (u : G n) :
    evec (n + 1) S ⟨n, u⟩ = tau n S u := by
  simp [evec]

lemma evec_other {n m : ℕ} (S : V n) (u : G m) (h1 : m ≠ n) (h2 : m + 1 ≠ n) :
    evec n S ⟨m, u⟩ = 0 := by
  cases n with
  | zero => simp [evec, h1]
  | succ n =>
    have : m ≠ n := fun h ↦ h2 (by omega)
    simp [evec, h1, this]

/-! ### Functionals -/

/-- `|Gₙ|⁻¹ = 1/(3·2ⁿ)`. -/
def invG (n : ℕ) : ℂ := ((3 * 2 ^ n : ℕ) : ℂ)⁻¹

lemma invG_mul (n : ℕ) : invG n * (3 * 2 ^ n : ℂ) = 1 := by
  unfold invG; push_cast; field_simp

lemma mul_invG (n : ℕ) : (3 * 2 ^ n : ℂ) * invG n = 1 := by
  rw [mul_comm]; exact invG_mul n

/-- σ-form coefficient of `evec n S`. -/
def alp (n : ℕ) (S : V n) (x : Γ → ℂ) : ℂ :=
  invG n * ∑ u : G n, conj (sgn n S * sig n S u) * x ⟨n, u⟩

/-- τ-form coefficient of `evec (n+1) S'`, read on level `n`. -/
def alq (n : ℕ) (S' : V (n + 1)) (x : Γ → ℂ) : ℂ :=
  invG n * ∑ u : G n, conj (tau n S' u) * x ⟨n, u⟩

lemma alp_add (n : ℕ) (S : V n) (x y : Γ → ℂ) : alp n S (x + y) = alp n S x + alp n S y := by
  simp [alp, mul_add, Finset.sum_add_distrib]

lemma alp_smul (n : ℕ) (S : V n) (c : ℂ) (x : Γ → ℂ) : alp n S (c • x) = c * alp n S x := by
  simp only [alp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

lemma alq_add (n : ℕ) (S' : V (n + 1)) (x y : Γ → ℂ) :
    alq n S' (x + y) = alq n S' x + alq n S' y := by
  simp [alq, mul_add, Finset.sum_add_distrib]

lemma alq_smul (n : ℕ) (S' : V (n + 1)) (c : ℂ) (x : Γ → ℂ) :
    alq n S' (c • x) = c * alq n S' x := by
  simp only [alq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

/-! ### Biorthogonality (D6) -/

lemma sum_pair_conj_mul {n : ℕ} (x y : G n) :
    ∑ u : G n, conj (pair y u) * pair x u = if x = y then (3 * 2 ^ n : ℂ) else 0 := by
  rw [← sum_pair_mul_conj]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

lemma alp_evec_self (n : ℕ) (S S₀ : V n) :
    alp n S (evec n S₀) = if S = S₀ then 1 else 0 := by
  have : ∀ u : G n, conj (sgn n S * sig n S u) * evec n S₀ ⟨n, u⟩ =
      (sgn n S * sgn n S₀) * (conj (pair (sigIdx (aa n) S) u) * pair (sigIdx (aa n) S₀) u) := by
    intro u; rw [evec_self, map_mul, conj_sgn]; simp only [sig]; ring
  simp only [alp, this, ← Finset.mul_sum, sum_pair_conj_mul, (sigIdx_injective (aa n)).eq_iff]
  by_cases h : S = S₀
  · subst h; simp [sgn_mul_self, ← mul_assoc, mul_comm (invG n), mul_invG]
  · simp [h, Ne.symm h]

lemma alp_evec_succ (n : ℕ) (S : V n) (S' : V (n + 1)) : alp n S (evec (n + 1) S') = 0 := by
  have : ∀ u : G n, conj (sgn n S * sig n S u) * evec (n + 1) S' ⟨n, u⟩ =
      sgn n S * (conj (pair (sigIdx (aa n) S) u) * pair (tauIdx (aa n) S') u) := by
    intro u; rw [evec_succ_prev, map_mul, conj_sgn]; simp only [sig, tau]; ring
  simp only [alp, this, ← Finset.mul_sum, sum_pair_conj_mul,
    if_neg (tauIdx_ne_sigIdx (aa n) S' S), mul_zero]

lemma alp_evec_other (n k : ℕ) (S : V n) (S₀ : V k) (h1 : n ≠ k) (h2 : n + 1 ≠ k) :
    alp n S (evec k S₀) = 0 := by
  simp [alp, evec_other S₀ _ h1 h2]

lemma alq_evec_succ (n : ℕ) (S' T' : V (n + 1)) :
    alq n S' (evec (n + 1) T') = if S' = T' then 1 else 0 := by
  simp only [alq, evec_succ_prev, tau, sum_pair_conj_mul, (tauIdx_injective (aa n)).eq_iff]
  by_cases h : S' = T'
  · subst h; simp [mul_comm (invG n), mul_invG]
  · simp [h, Ne.symm h]

lemma alq_evec_self (n : ℕ) (S' : V (n + 1)) (S : V n) : alq n S' (evec n S) = 0 := by
  have : ∀ u : G n, conj (tau n S' u) * evec n S ⟨n, u⟩ =
      sgn n S * (conj (pair (tauIdx (aa n) S') u) * pair (sigIdx (aa n) S) u) := by
    intro u; rw [evec_self]; simp only [sig, tau]; ring
  simp only [alq, this, ← Finset.mul_sum, sum_pair_conj_mul,
    if_neg (tauIdx_ne_sigIdx (aa n) S' S).symm, mul_zero]

lemma alq_evec_other (n k : ℕ) (S' : V (n + 1)) (S₀ : V k) (h1 : n ≠ k) (h2 : n + 1 ≠ k) :
    alq n S' (evec k S₀) = 0 := by
  simp [alq, evec_other S₀ _ h1 h2]

end

end Funktor.Goose
