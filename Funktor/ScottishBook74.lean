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
import FormalConjectures.ScottishBook.«74»
import Funktor.ScottishBook73

/-!
# Scottish Book Problem 74: coefficient bound from the polarization constant

Proof of `ScottishBook74.scottish_book_74` (the route of the 2015 commentary: via Problem 73),
details in our words. For each monomial `t^k` of `W` (with `k₁ + ⋯ + kₙ = n`) choose a word
`c : Fin n → Fin n` taking the value `i` exactly `kᵢ` times. The symmetric `n`-linear form on
`ℓ¹ⁿ`
`F(v₁, …, vₙ) = Σ_k (a_k / n!) Σ_σ Π_j (vⱼ)_{c_k (σ j)}`
has diagonal `F(x, …, x) = W(x)`, so `|F(x, …, x)| ≤ 1` on the unit ball and `‖F‖ ≤ nⁿ / n!` by
Problem 73. At the basis vectors `vⱼ = e_{c_k j}` the inner sum counts the permutations with
`c_{k'} ∘ σ = c_k`: none for `k' ≠ k`, and `Π kᵢ!` for `k' = k` (the stabilizer of the word).
Hence `|a_k| Π kᵢ! / n! = |F(v)| ≤ nⁿ / n!`.
-/

open ScottishBook74 Funktor.ScottishBook73

namespace Funktor.ScottishBook74

open Finset

variable {n : ℕ}

/-- A word with prescribed letter multiplicities. -/
lemma exists_word (k : Fin n →₀ ℕ) :
    ∃ c : Fin n → Fin n, ∀ i, ∑ i, k i = n → Fintype.card {j // c j = i} = k i := by
  by_cases hk : ∑ i, k i = n
  · have hcard : Fintype.card (Σ i : Fin n, Fin (k i)) = n := by
      simp [Fintype.card_sigma, hk]
    set e := Fintype.equivFinOfCardEq hcard
    refine ⟨fun j ↦ (e.symm j).1, fun i _ ↦ ?_⟩
    rw [Fintype.card_congr (e.symm.subtypeEquiv (p := fun j ↦ (e.symm j).1 = i)
      (q := fun x : (Σ i : Fin n, Fin (k i)) ↦ x.1 = i) fun j ↦ Iff.rfl),
      Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]
  · exact ⟨id, fun _ h ↦ absurd h hk⟩

/-- The symmetrization of the monomial form `Π_j (vⱼ)_{c j}`. -/
noncomputable def Sym (c : Fin n → Fin n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ L1 n) ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
      fun i ↦ PiLp.proj 1 (fun _ : Fin n ↦ ℝ) (c (σ i))

lemma Sym_apply (c : Fin n → Fin n) (v : Fin n → L1 n) :
    Sym c v = ∑ σ : Equiv.Perm (Fin n), ∏ i, v i (c (σ i)) := by
  simp [Sym, ContinuousMultilinearMap.mkPiAlgebra_apply]

lemma Sym_symm (c : Fin n → Fin n) (τ : Equiv.Perm (Fin n)) (v : Fin n → L1 n) :
    Sym c (v ∘ τ) = Sym c v := by
  rw [Sym_apply, Sym_apply]
  have h : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (v ∘ τ) i (c (σ i)) = ∏ j, v j (c ((σ * τ⁻¹) j)) := by
    intro σ
    rw [← Equiv.prod_comp τ (fun j ↦ v j (c ((σ * τ⁻¹) j)))]
    refine prod_congr rfl fun i _ ↦ ?_
    simp
  rw [sum_congr rfl fun σ _ ↦ h σ]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ ↦ ∏ j, v j (c (σ j)))

lemma Sym_diag (c : Fin n → Fin n) (x : L1 n) :
    Sym c (fun _ ↦ x) = n.factorial * ∏ i, x (c i) := by
  rw [Sym_apply]
  have h : ∀ σ : Equiv.Perm (Fin n), ∏ i, x (c (σ i)) = ∏ i, x (c i) :=
    fun σ ↦ Equiv.prod_comp σ (fun i ↦ x (c i))
  rw [sum_congr rfl fun σ _ ↦ h σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

lemma Sym_basis (c c' : Fin n → Fin n) :
    Sym c' (fun j ↦ PiLp.single 1 (c j) (1 : ℝ)) =
      Fintype.card {σ : Equiv.Perm (Fin n) // c' ∘ σ = c} := by
  rw [Sym_apply]
  simp only [PiLp.single_apply]
  rw [sum_congr rfl fun σ _ ↦ Fintype.prod_boole, Fintype.card_subtype, natCast_card_filter]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp [funext_iff]

lemma prod_word (c : Fin n → Fin n) (k : Fin n →₀ ℕ)
    (hc : ∀ i, Fintype.card {j // c j = i} = k i) (x : Fin n → ℝ) :
    ∏ j, x (c j) = ∏ i, x i ^ k i := by
  rw [← Fintype.prod_fiberwise c (fun j ↦ x (c j))]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prod_congr rfl fun j _ ↦ by rw [j.2], prod_const, card_univ, hc i]

lemma card_eq_of_comp {c c' : Fin n → Fin n} {k k' : Fin n →₀ ℕ}
    (hc : ∀ i, Fintype.card {j // c j = i} = k i) (hc' : ∀ i, Fintype.card {j // c' j = i} = k' i)
    {σ : Equiv.Perm (Fin n)} (hσ : c' ∘ σ = c) : k' = k := by
  ext i
  rw [← hc i, ← hc' i, ← hσ]
  exact (Fintype.card_congr (σ.subtypeEquiv fun j ↦ Iff.rfl)).symm

theorem scottish_book_74 : type_of% ScottishBook74.scottish_book_74 := by
  intro n W hW hb k
  have hrhs : 0 ≤ (n : ℝ) ^ n / ∏ i, ((k i).factorial : ℝ) := by positivity
  by_cases hk : k ∈ W.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hk, abs_zero]
    exact hrhs
  have hdeg : ∀ d ∈ W.support, ∑ i, d i = n := by
    intro d hd
    by_contra h
    exact MvPolynomial.mem_support_iff.1 hd (hW.coeff_eq_zero (by
      rwa [Finsupp.degree_eq_sum]))
  choose c hc using exists_word (n := n)
  set F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ L1 n) ℝ :=
    ∑ d ∈ W.support, (W.coeff d / n.factorial) • Sym (c d) with hF
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hFapply : ∀ v, F v = ∑ d ∈ W.support, W.coeff d / n.factorial * Sym (c d) v := by
    intro v
    simp [hF]
  have hFsymm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → L1 n), F (v ∘ σ) = F v := by
    intro σ v
    rw [hFapply, hFapply]
    exact sum_congr rfl fun d _ ↦ by rw [Sym_symm]
  have hFdiag : ∀ x : L1 n, F (fun _ ↦ x) = MvPolynomial.eval (⇑x) W := by
    intro x
    rw [hFapply, MvPolynomial.eval_eq']
    refine sum_congr rfl fun d hd ↦ ?_
    rw [Sym_diag, prod_word (c d) d (fun i ↦ hc d i (hdeg d hd))]
    field_simp
  have hbound : ∀ x : L1 n, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ 1 := by
    intro x hx
    rw [hFdiag, Real.norm_eq_abs]
    refine hb _ ?_
    rw [PiLp.norm_eq_of_L1] at hx
    simpa [Real.norm_eq_abs] using hx
  have hnorm := mem_polarizationConstants (L1 n) ℝ F hFsymm 1 hbound
  rw [mul_one] at hnorm
  set v : Fin n → L1 n := fun j ↦ PiLp.single 1 (c k j) (1 : ℝ)
  have hFv : F v = W.coeff k / n.factorial * ∏ i, ((k i).factorial : ℝ) := by
    rw [hFapply, sum_eq_single k]
    · rw [Sym_basis, DomMulAct.stabilizer_card]
      push_cast
      simp_rw [fun i ↦ hc k i (hdeg k hk)]
    · intro d hd hdk
      rw [Sym_basis]
      have : Fintype.card {σ : Equiv.Perm (Fin n) // c d ∘ σ = c k} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨σ, hσ⟩ ↦ hdk (card_eq_of_comp (fun i ↦ hc k i (hdeg k hk))
          (fun i ↦ hc d i (hdeg d hd)) hσ)⟩
      rw [this, Nat.cast_zero, mul_zero]
    · exact fun h ↦ absurd hk h
  have hle : ‖F v‖ ≤ ‖F‖ := by
    have := F.le_opNorm v
    simpa [v, PiLp.norm_single] using this
  have hprod : (0 : ℝ) < ∏ i, ((k i).factorial : ℝ) := by positivity
  rw [hFv, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hfac, abs_of_pos hprod] at hle
  rw [le_div_iff₀ hprod]
  have h1 := hle.trans hnorm
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfac] at h1
  exact h1

/-- Sharpness at `k = (1, …, 1)`: the polynomial `nⁿ t₁ ⋯ tₙ` (AM-GM on the `ℓ¹` ball). -/
theorem scottish_book_74_sharp : type_of% ScottishBook74.scottish_book_74.variants.sharp := by
  intro n k hk
  obtain rfl : k = Finsupp.equivFunOnFinite.symm 1 := by ext i; simp [hk]
  refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm 1) ((n : ℝ) ^ n), ?_, ?_, ?_⟩
  · refine MvPolynomial.isHomogeneous_monomial _ ?_
    simp [Finsupp.degree_eq_sum]
  · intro t ht
    rw [MvPolynomial.eval_monomial]
    simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.one_apply, pow_one]
    have := abs_prod_le (WithLp.toLp 1 t) (by
      rw [PiLp.norm_eq_of_L1]; simpa [Real.norm_eq_abs] using ht)
    have hpow : (0 : ℝ) < (n : ℝ) ^ n := by exact_mod_cast Nat.pow_self_pos
    rw [abs_mul, abs_of_pos hpow]
    calc (n : ℝ) ^ n * |∏ i, t i| ≤ (n : ℝ) ^ n * (1 / (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (by simpa using this) hpow.le
      _ = 1 := by field_simp
  · simp

end Funktor.ScottishBook74
