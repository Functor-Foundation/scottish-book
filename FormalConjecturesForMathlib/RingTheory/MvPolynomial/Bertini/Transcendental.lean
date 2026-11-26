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

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
/-!
# Bertini-type theorem, step 1: descent of rational functions

Core of lemma L* of the Bertini argument. Let `k ⊆ F` be fields with `k` infinite and
algebraically closed in `F`. If a rational function `p / q` over `F` in the variables `T` satisfies
a nontrivial polynomial equation with coefficients in `k[T]`, then `p / q` is a quotient of two
polynomials over `k` (`exists_descent`).

The field form `mem_adjoin_of_isAlgebraic` (lemma L*) combines `exists_descent` with
`sum_coeff_mul_pow_eq_zero_of_aeval_div_eq_zero` (homogenisation of a root),
`exists_sum_map_coeff_mul_pow_eq_zero_of_isAlgebraic` (a relation over `k[T]`) and
`div_mem_adjoin_of_map_mul_eq` (from `p' q = q' p` back to `k(τ)`).

Proof: at a point `a ∈ k^ι` the value `p(a) / q(a)` is algebraic over `k`, hence lies in `k`. Apply
a `k`-linear functional `φ : F → k` to the coefficients of `p` and `q`; the resulting polynomials
`p'`, `q'` over `k` satisfy `p' q = q' p` at all such points, hence identically.

Auxiliary lemmas: `isAlgebraic_eval_div_of_sum_eq_zero` (the value at a point is algebraic),
`eval_coeffMap_eq_mul_of_eval_eq` and `eval_map_coeffMap_mul_sub_eq_zero` (`p' q - q' p` vanishes
at every point where `p / q` takes an algebraic value).

The constant case `exists_const` (`p / q` algebraic over `k` forces `p = ρ q`) uses
`aeval_div_eq_zero_of_sum_coeff_mul_pow_eq_zero` (dehomogenisation of a root),
`exists_mem_roots_eq_mul_of_aeval_div_eq_zero` (an algebraic value is a root in `k`) and
`MvPolynomial.exists_mem_eq_C_mul_of_forall_eval` (pointwise proportionality with finitely many
factors gives a global one).

The field form `mem_range_of_isAlgebraic` (lemma L1') combines `exists_const` with
`sum_C_coeff_mul_pow_eq_zero_of_aeval_div_aeval_eq_zero` (homogenisation of a root over
polynomials in algebraically independent elements) and `aeval_div_aeval_eq_algebraMap_of_eq_C_mul`
(a quotient `p(τ) / q(τ)` with `p = c q` equals `c`).
-/

@[expose] public section

namespace Bertini

open MvPolynomial

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {ι : Type*}

/-- Apply a `k`-linear functional to the coefficients of a polynomial over `F`. -/
noncomputable def coeffMap (φ : F →ₗ[k] k) (p : MvPolynomial ι F) : MvPolynomial ι k :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

lemma coeff_coeffMap (φ : F →ₗ[k] k) (p : MvPolynomial ι F) (m : ι →₀ ℕ) :
    (coeffMap φ p).coeff m = φ (p.coeff m) := by
  classical
  simp only [coeffMap, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- `algebraMap k F` commutes with the monomial product `∏ i ∈ m.support, a i ^ m i`. -/
lemma algebraMap_prod_pow_support (a : ι → k) (m : ι →₀ ℕ) :
    algebraMap k F (∏ i ∈ m.support, a i ^ m i) = ∏ i ∈ m.support, algebraMap k F (a i) ^ m i := by
  simp [map_prod]

lemma eval_coeffMap (φ : F →ₗ[k] k) (p : MvPolynomial ι F) (a : ι → k) :
    eval a (coeffMap φ p) = φ (eval (fun i ↦ algebraMap k F (a i)) p) := by
  rw [coeffMap, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_monomial, Finsupp.prod, ← algebraMap_prod_pow_support a m, mul_comm (p.coeff m),
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma eval₂_algebraMap (a : ι → k) (c : MvPolynomial ι k) :
    eval₂ (algebraMap k F) (fun i ↦ algebraMap k F (a i)) c = algebraMap k F (eval a c) := by
  induction c using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma eval_map_algebraMap (a : ι → k) (c : MvPolynomial ι k) :
    eval (fun i ↦ algebraMap k F (a i)) (map (algebraMap k F) c) = algebraMap k F (eval a c) := by
  rw [eval_map, eval₂_algebraMap]

/-- **Dehomogenised root.** If `Q ≠ 0` and `∑_{j ≤ D} b_j P^j Q^(D - j) = 0`, where `b_j` are the
coefficients of a polynomial `B` of degree at most `D`, then `P / Q` is a root of `B`. -/
theorem aeval_div_eq_zero_of_sum_coeff_mul_pow_eq_zero {R A : Type*} [CommRing R] [Field A]
    [Algebra R A] {P Q : A} (hQ : Q ≠ 0) {B : Polynomial R} {D : ℕ} (hD : B.natDegree ≤ D)
    (h : ∑ j ∈ Finset.range (D + 1), algebraMap R A (B.coeff j) * P ^ j * Q ^ (D - j) = 0) :
    Polynomial.aeval (P / Q) B = 0 := by
  rw [Polynomial.aeval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le hD)]
  apply mul_left_injective₀ (pow_ne_zero D hQ)
  simp only [zero_mul, Finset.sum_mul]
  rw [← h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : Q ^ D = Q ^ j * Q ^ (D - j) := by rw [← pow_add, Nat.add_sub_cancel' hjD]
  have hQj : Q ^ j ≠ 0 := pow_ne_zero _ hQ
  rw [Algebra.smul_def, div_pow, hpow]
  field_simp

/-- **Homogenised root.** If `Q ≠ 0` and `∑_{j ≤ D} b_j P^j Q^(D - j) = 0`, where `b_j` are the
coefficients of a nonzero polynomial `B` over `k` of degree at most `D`, then `P / Q` is algebraic
over `k` (a root of `B`). -/
theorem isAlgebraic_div_of_sum_coeff_mul_pow_eq_zero {P Q : F} (hQ : Q ≠ 0) {B : Polynomial k}
    (hB : B ≠ 0) {D : ℕ} (hD : B.natDegree ≤ D)
    (h : ∑ j ∈ Finset.range (D + 1), algebraMap k F (B.coeff j) * P ^ j * Q ^ (D - j) = 0) :
    IsAlgebraic k (P / Q) :=
  ⟨B, hB, aeval_div_eq_zero_of_sum_coeff_mul_pow_eq_zero hQ hD h⟩

/-- **Homogenisation of a root.** If `Q ≠ 0` and `P / Q` is a root of a polynomial `B` of degree
at most `D`, then `∑_{j ≤ D} b_j P^j Q^(D - j) = 0`, where `b_j` are the coefficients of `B`. -/
theorem sum_coeff_mul_pow_eq_zero_of_aeval_div_eq_zero {R A : Type*} [CommRing R] [Field A]
    [Algebra R A] {P Q : A} (hQ : Q ≠ 0) {B : Polynomial R} {D : ℕ} (hD : B.natDegree ≤ D)
    (h : Polynomial.aeval (P / Q) B = 0) :
    ∑ j ∈ Finset.range (D + 1), algebraMap R A (B.coeff j) * P ^ j * Q ^ (D - j) = 0 := by
  rw [Polynomial.aeval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le hD)] at h
  have h2 := congrArg (· * Q ^ D) h
  simp only [zero_mul, Finset.sum_mul] at h2
  refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) h2
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : Q ^ D = Q ^ j * Q ^ (D - j) := by rw [← pow_add, Nat.add_sub_cancel' hjD]
  have hQj : Q ^ j ≠ 0 := pow_ne_zero _ hQ
  rw [Algebra.smul_def, div_pow, hpow]
  field_simp

/-- Over an infinite field `k ⊆ F`, a polynomial over `F` vanishing at every point of `k^ι` is
zero. -/
theorem _root_.MvPolynomial.eq_zero_of_forall_eval_algebraMap_eq_zero [Infinite k]
    {f : MvPolynomial ι F} (h : ∀ a : ι → k, eval (fun i ↦ algebraMap k F (a i)) f = 0) :
    f = 0 := by
  refine funext_set (fun _ ↦ Set.range (algebraMap k F))
    (fun _ ↦ Set.infinite_range_of_injective (algebraMap k F).injective) fun x hx ↦ ?_
  choose a ha using fun i ↦ hx i (Set.mem_univ i)
  rw [show x = fun i ↦ algebraMap k F (a i) from funext fun i ↦ (ha i).symm, h a, map_zero]

/- ### Auxiliary lemmas for the descent -/

/-- If `p(a) / q(a) = v` with `v ∈ k` at a point `a ∈ k^ι`, then also `p'(a) = v q'(a)` for the
polynomials `p'`, `q'` obtained by applying a `k`-linear functional `φ` to the coefficients. -/
lemma eval_coeffMap_eq_mul_of_eval_eq (φ : F →ₗ[k] k) {p q : MvPolynomial ι F} {a : ι → k}
    {v : k} (h : eval (fun i ↦ algebraMap k F (a i)) p =
      algebraMap k F v * eval (fun i ↦ algebraMap k F (a i)) q) :
    eval a (coeffMap φ p) = v * eval a (coeffMap φ q) := by
  rw [eval_coeffMap, eval_coeffMap, h, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- If `∑ j, A_j p^j q^(D - j) = 0` with `A_j ∈ k[T]`, then at every point `a ∈ k^ι` with
`q(a) ≠ 0` and `A_j(a) ≠ 0` for some `j`, the value `p(a) / q(a)` is algebraic over `k`. -/
theorem isAlgebraic_eval_div_of_sum_eq_zero {p q : MvPolynomial ι F}
    {A : Polynomial (MvPolynomial ι k)} {D : ℕ} (hD : A.natDegree ≤ D)
    (h : ∑ j ∈ Finset.range (D + 1),
      map (algebraMap k F) (A.coeff j) * p ^ j * q ^ (D - j) = 0)
    {a : ι → k} (hqa : eval (fun i ↦ algebraMap k F (a i)) q ≠ 0) {j₀ : ℕ}
    (hA : eval a (A.coeff j₀) ≠ 0) :
    IsAlgebraic k (eval (fun i ↦ algebraMap k F (a i)) p /
      eval (fun i ↦ algebraMap k F (a i)) q) := by
  refine isAlgebraic_div_of_sum_coeff_mul_pow_eq_zero hqa
    (fun h0 ↦ hA (by simpa using congrArg (·.coeff j₀) h0))
    (Polynomial.natDegree_map_le.trans hD) ?_
  rw [← map_zero (eval fun i ↦ algebraMap k F (a i)), ← h, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, eval_map_algebraMap, Polynomial.coeff_map]

/-- Let `k` be algebraically closed in `F` and `a ∈ k^ι` a point with `q(a) ≠ 0` and
`p(a) / q(a)` algebraic over `k`. Then `p' q - q' p` vanishes at `a`, where `p'`, `q'` are
obtained from `p`, `q` by applying a `k`-linear functional `φ` to the coefficients. -/
theorem eval_map_coeffMap_mul_sub_eq_zero
    (hk : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) (φ : F →ₗ[k] k)
    {p q : MvPolynomial ι F} {a : ι → k} (hqa : eval (fun i ↦ algebraMap k F (a i)) q ≠ 0)
    (hv : IsAlgebraic k (eval (fun i ↦ algebraMap k F (a i)) p /
      eval (fun i ↦ algebraMap k F (a i)) q)) :
    eval (fun i ↦ algebraMap k F (a i))
      (map (algebraMap k F) (coeffMap φ p) * q - map (algebraMap k F) (coeffMap φ q) * p) =
        0 := by
  obtain ⟨v₀, hv₀⟩ := hk _ hv
  have hPQ : eval (fun i ↦ algebraMap k F (a i)) p =
      algebraMap k F v₀ * eval (fun i ↦ algebraMap k F (a i)) q := by
    rw [hv₀]; field_simp
  rw [map_sub, map_mul, map_mul, eval_map_algebraMap, eval_map_algebraMap,
    eval_coeffMap_eq_mul_of_eval_eq φ hPQ, hPQ, map_mul]
  ring

/-- **Descent of rational functions.** If `k` is infinite and algebraically closed in `F`, and
`p / q` (with `p q : F[T]`, `q ≠ 0`) satisfies the nontrivial equation
`∑ j, A_j p^j q^(D - j) = 0` with `A_j ∈ k[T]`, then `p / q = p' / q'` with `p' q' : k[T]`. -/
theorem exists_descent [Infinite k]
    (hk : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range)
    (p q : MvPolynomial ι F) (hq : q ≠ 0)
    (A : Polynomial (MvPolynomial ι k)) (hA : A ≠ 0) (D : ℕ) (hD : A.natDegree ≤ D)
    (h : ∑ j ∈ Finset.range (D + 1),
      map (algebraMap k F) (A.coeff j) * p ^ j * q ^ (D - j) = 0) :
    ∃ p' q' : MvPolynomial ι k, q' ≠ 0 ∧
      map (algebraMap k F) p' * q = map (algebraMap k F) q' * p := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp hq
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hm₀
  obtain ⟨j₀, hj₀⟩ : ∃ j, A.coeff j ≠ 0 := ⟨_, Polynomial.leadingCoeff_ne_zero.2 hA⟩
  have hq' : coeffMap φ q ≠ 0 := fun h0 ↦ hφ (by rw [← coeff_coeffMap, h0, coeff_zero])
  refine ⟨coeffMap φ p, coeffMap φ q, hq', ?_⟩
  have hA0 : map (algebraMap k F) (A.coeff j₀) ≠ 0 := fun h0 ↦
    hj₀ (map_injective _ (algebraMap k F).injective (h0.trans (map_zero _).symm))
  have hzero : (map (algebraMap k F) (coeffMap φ p) * q - map (algebraMap k F) (coeffMap φ q) * p) *
      (q * map (algebraMap k F) (A.coeff j₀)) = 0 := by
    refine eq_zero_of_forall_eval_algebraMap_eq_zero (k := k) fun a ↦ ?_
    by_cases hqa : eval (fun i ↦ algebraMap k F (a i)) q = 0
    · simp [hqa]
    by_cases haa : eval a (A.coeff j₀) = 0
    · rw [map_mul, map_mul, eval_map_algebraMap, haa, map_zero, mul_zero, mul_zero]
    rw [map_mul, eval_map_coeffMap_mul_sub_eq_zero hk φ hqa
      (isAlgebraic_eval_div_of_sum_eq_zero hD h hqa haa), zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (mul_ne_zero hq hA0))

/- ### Auxiliary lemmas for constancy -/

/-- Over an infinite domain `R`, if at every point where `q` does not vanish the value of `p` is
`c i` times the value of `q` for some `i` in a finite set `s`, then `p = c i * q` for a single
`i ∈ s`. -/
theorem _root_.MvPolynomial.exists_mem_eq_C_mul_of_forall_eval {R κ : Type*} [CommRing R]
    [IsDomain R] [Infinite R] {p q : MvPolynomial ι R} (hq : q ≠ 0) (s : Finset κ) (c : κ → R)
    (h : ∀ a : ι → R, eval a q ≠ 0 → ∃ i ∈ s, eval a p = c i * eval a q) :
    ∃ i ∈ s, p = C (c i) * q := by
  have hzero : q * ∏ i ∈ s, (p - C (c i) * q) = 0 := MvPolynomial.funext fun a ↦ by
    rw [map_mul, map_prod, map_zero]
    by_cases hqa : eval a q = 0
    · rw [hqa, zero_mul]
    obtain ⟨i, hi, hpi⟩ := h a hqa
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ?_)
    rw [map_sub, map_mul, eval_C, hpi, sub_self]
  obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hq)
  exact ⟨i, hi, sub_eq_zero.mp hi0⟩

/-- If `k` is algebraically closed in `F` and `P / Q`, with `Q ≠ 0`, is a root of a nonzero
polynomial `B` over `k`, then `P = ρ Q` for a root `ρ ∈ k` of `B`. -/
theorem exists_mem_roots_eq_mul_of_aeval_div_eq_zero
    (hk : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range) {B : Polynomial k} (hB : B ≠ 0)
    {P Q : F} (hQ : Q ≠ 0) (h : Polynomial.aeval (P / Q) B = 0) :
    ∃ ρ ∈ B.roots, P = algebraMap k F ρ * Q := by
  obtain ⟨ρ, hρ : algebraMap k F ρ = P / Q⟩ := hk _ ⟨B, hB, h⟩
  refine ⟨ρ, (Polynomial.mem_roots hB).mpr (Polynomial.IsRoot.def.mpr ?_), ?_⟩
  · apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hρ, h]
  · rw [hρ, div_mul_cancel₀ _ hQ]

/-- **Constancy.** If `k` is algebraically closed in the infinite field `F` and `p / q` (with
`p q : F[T]`, `q ≠ 0`) is a root of a nonzero polynomial `B` over `k`, then `p = ρ q` for a
constant `ρ ∈ k`. -/
theorem exists_const [Infinite F]
    (hk : ∀ x : F, IsAlgebraic k x → x ∈ (algebraMap k F).range)
    (p q : MvPolynomial ι F) (hq : q ≠ 0)
    (B : Polynomial k) (hB : B ≠ 0) (D : ℕ) (hD : B.natDegree ≤ D)
    (h : ∑ j ∈ Finset.range (D + 1), C (algebraMap k F (B.coeff j)) * p ^ j * q ^ (D - j) = 0) :
    ∃ ρ : k, p = C (algebraMap k F ρ) * q := by
  classical
  obtain ⟨ρ, -, hρ⟩ := exists_mem_eq_C_mul_of_forall_eval hq B.roots.toFinset (algebraMap k F)
    fun a hqa ↦ by
      simp only [Multiset.mem_toFinset]
      refine exists_mem_roots_eq_mul_of_aeval_div_eq_zero hk hB hqa
        (aeval_div_eq_zero_of_sum_coeff_mul_pow_eq_zero hqa hD ?_)
      simpa using congrArg (eval a) h
  exact ⟨ρ, hρ⟩

section field

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **Polynomial relation over `k[τ]`.** Let `K ⊆ L ⊆ M` be fields and let `τ` be algebraically
independent over `L`. If `p(τ) / q(τ)`, with `p q : L[T]` and `q(τ) ≠ 0`, is algebraic over
`K[τ]`, then `∑_{j ≤ D} A_j p^j q^(D - j) = 0` for a nonzero `A` over `K[T]` of degree at most
`D`. -/
theorem exists_sum_map_coeff_mul_pow_eq_zero_of_isAlgebraic {L : Type*} [Field L] [Algebra K L]
    [Algebra L M] [IsScalarTower K L M] {τ : ι → M} (hτ : AlgebraicIndependent L τ)
    {p q : MvPolynomial ι L} (hq : aeval τ q ≠ 0)
    (halg : IsAlgebraic (Algebra.adjoin K (Set.range τ)) (aeval τ p / aeval τ q)) :
    ∃ (A : Polynomial (MvPolynomial ι K)) (D : ℕ), A ≠ 0 ∧ A.natDegree ≤ D ∧
      ∑ j ∈ Finset.range (D + 1), map (algebraMap K L) (A.coeff j) * p ^ j * q ^ (D - j) = 0 := by
  have hτK : AlgebraicIndependent K τ := hτ.restrictScalars (algebraMap K L).injective
  obtain ⟨P, hP0, hPw⟩ := halg
  refine ⟨P.map hτK.repr.toRingHom, P.natDegree,
    (Polynomial.map_ne_zero_iff hτK.aevalEquiv.symm.injective).mpr hP0,
    Polynomial.natDegree_map_le, hτ ?_⟩
  rw [map_zero, map_sum, ← sum_coeff_mul_pow_eq_zero_of_aeval_div_eq_zero hq le_rfl hPw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, aeval_map_algebraMap, Polynomial.coeff_map]
  simp [hτK.aeval_repr]

/-- Let `τ` be algebraically independent over `K ⊆ L`. If `p' q = q' p` with `p q : L[T]`,
`q(τ) ≠ 0` and `p' q' : K[T]`, `q' ≠ 0`, then `p(τ) / q(τ) ∈ K(τ)`. -/
theorem div_mem_adjoin_of_map_mul_eq {L : Type*} [Field L] [Algebra K L] [Algebra L M]
    [IsScalarTower K L M] {τ : ι → M} (hτ : AlgebraicIndependent K τ) {p q : MvPolynomial ι L}
    (hq : aeval τ q ≠ 0) {p' q' : MvPolynomial ι K} (hq' : q' ≠ 0)
    (h : map (algebraMap K L) p' * q = map (algebraMap K L) q' * p) :
    aeval τ p / aeval τ q ∈ IntermediateField.adjoin K (Set.range τ) := by
  have hq'0 : aeval τ q' ≠ 0 := fun h0 ↦ hq' (hτ (by rw [h0, map_zero]))
  have h3 := congrArg (aeval τ) h
  rw [map_mul, map_mul, aeval_map_algebraMap, aeval_map_algebraMap] at h3
  refine (IntermediateField.mem_adjoin_range_iff K τ _).mpr ⟨p', q', ?_⟩
  field_simp
  linear_combination -h3

open IntermediateField.algebraAdjoinAdjoin in
/-- **Lemma L\*** (field form). Let `K ⊆ F ⊆ M` be fields with `K` infinite and algebraically
closed in `F`, and let `τ` be algebraically independent over `F`. An element of `F(τ)` that is
algebraic over `K(τ)` lies in `K(τ)`. -/
theorem mem_adjoin_of_isAlgebraic [Infinite K] (F : IntermediateField K M)
    (hK : ∀ x : F, IsAlgebraic K x → x ∈ (algebraMap K F).range)
    (τ : ι → M) (hτ : AlgebraicIndependent F τ) (w : M)
    (hw : w ∈ IntermediateField.adjoin F (Set.range τ))
    (halg : IsAlgebraic (IntermediateField.adjoin K (Set.range τ)) w) :
    w ∈ IntermediateField.adjoin K (Set.range τ) := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff F τ w).mp hw
  by_cases hq0 : aeval τ q = 0
  · rw [hq0, div_zero]; exact zero_mem _
  have hq : q ≠ 0 := fun h0 ↦ hq0 (by rw [h0, map_zero])
  obtain ⟨A, D, hA0, hAD, hrel⟩ := exists_sum_map_coeff_mul_pow_eq_zero_of_isAlgebraic hτ hq0
    ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K (Set.range τ))
      (IntermediateField.adjoin K (Set.range τ)) M).mpr halg)
  obtain ⟨p', q', hq', heq⟩ := exists_descent hK p q hq A hA0 D hAD hrel
  exact div_mem_adjoin_of_map_mul_eq (hτ.restrictScalars (algebraMap K F).injective) hq0 hq' heq

/-- **Homogenisation of a root in `L[τ]`.** Let `K ⊆ L ⊆ M` be fields and let `τ` be
algebraically independent over `L`. If `p(τ) / q(τ)`, with `p q : L[T]` and `q(τ) ≠ 0`, is a root
of a polynomial `B` over `K` of degree at most `D`, then `∑_{j ≤ D} b_j p^j q^(D - j) = 0` in
`L[T]`, where `b_j` are the coefficients of `B`. -/
theorem sum_C_coeff_mul_pow_eq_zero_of_aeval_div_aeval_eq_zero {L : Type*} [Field L]
    [Algebra K L] [Algebra L M] [IsScalarTower K L M] {τ : ι → M}
    (hτ : AlgebraicIndependent L τ) {p q : MvPolynomial ι L} (hq : aeval τ q ≠ 0)
    {B : Polynomial K} {D : ℕ} (hD : B.natDegree ≤ D)
    (h : Polynomial.aeval (aeval τ p / aeval τ q) B = 0) :
    ∑ j ∈ Finset.range (D + 1), C (algebraMap K L (B.coeff j)) * p ^ j * q ^ (D - j) = 0 := by
  apply hτ
  rw [map_zero, map_sum, ← sum_coeff_mul_pow_eq_zero_of_aeval_div_eq_zero hq hD h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, aeval_C, ← IsScalarTower.algebraMap_apply]

/-- If `p = c q` with `c` a constant and `q(τ) ≠ 0`, then `p(τ) / q(τ) = c`. -/
theorem aeval_div_aeval_eq_algebraMap_of_eq_C_mul {L : Type*} [Field L] [Algebra L M]
    {τ : ι → M} {p q : MvPolynomial ι L} {c : L} (hq : aeval τ q ≠ 0) (h : p = C c * q) :
    aeval τ p / aeval τ q = algebraMap L M c := by
  rw [h, map_mul, aeval_C]
  field_simp

/-- **Lemma L1'** (field form). If `τ` is algebraically independent over the infinite field `K`,
then an element of `K(τ)` that is algebraic over `K` lies in `K`. -/
theorem mem_range_of_isAlgebraic [Infinite K] (τ : ι → M) (hτ : AlgebraicIndependent K τ) (w : M)
    (hw : w ∈ IntermediateField.adjoin K (Set.range τ)) (halg : IsAlgebraic K w) :
    w ∈ (algebraMap K M).range := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff K τ w).mp hw
  by_cases hq0 : aeval τ q = 0
  · rw [hq0, div_zero]; exact zero_mem _
  have hq : q ≠ 0 := fun h0 ↦ hq0 (by rw [h0, map_zero])
  obtain ⟨B, hB0, hBw⟩ := halg
  obtain ⟨ρ, hρ⟩ := exists_const (k := K) (F := K) (fun x _ ↦ ⟨x, rfl⟩) p q hq B hB0 B.natDegree
    le_rfl (sum_C_coeff_mul_pow_eq_zero_of_aeval_div_aeval_eq_zero hτ hq0 le_rfl hBw)
  exact ⟨_, (aeval_div_aeval_eq_algebraMap_of_eq_C_mul hq0 hρ).symm⟩

end field

end Bertini
