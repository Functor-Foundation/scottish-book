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

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Real zeros of plane polynomials of constant sign

Write `X` for the inner and `Y` for the outer variable of `k[X][Y]`. An irreducible polynomial
`Q ∈ k[X][Y]` over an ordered field that never changes sign has only finitely many zeros in `k²`:
at a zero it has a local extremum in `Y`, so (over `ℝ`) its derivative in `Y` vanishes there as
well; an irreducible polynomial and its derivative are coprime over the field of rational
functions in `X` (Gauss's lemma), so a resultant gives a nonzero polynomial in `X` vanishing at
every common zero; finally, an irreducible polynomial of constant sign does not vanish on a whole
line `X = a`, since it would then be a multiple of `X - a`.

As a consequence, if every irreducible factor of a nonzero `P ∈ ℝ[x₀, x₁]` is everywhere
nonnegative or everywhere nonpositive, the zero set of `P` is finite and its complement in `ℝ²`
is path-connected. This is the sufficiency half of Auerbach's criterion in the plane, Lemma 1 in
the second-edition commentary to Scottish Book Problem 148 (Mauldin (ed.), 2015, pp. 247–248);
the proof there passes to complex factors and Bézout's theorem instead.

## Main results

* `Polynomial.Bivariate.finite_setOf_evalEval_eq_zero_of_irreducible`: finiteness for
  `Q ∈ ℝ[X][Y]`.
* `MvPolynomial.finite_setOf_eval_eq_zero_of_irreducible`: the same for `Q ∈ ℝ[x₀, x₁]`.
* `MvPolynomial.finite_setOf_eval_eq_zero_of_semidefinite`: finiteness of the zero set of `P`
  when all its irreducible factors have constant sign.
* `MvPolynomial.isPathConnected_setOf_eval_ne_zero_of_semidefinite`: the complement of that zero
  set is path-connected.
-/

@[expose] public section

namespace Polynomial

open scoped Polynomial.Bivariate

/-- `C (X - C a)` divides `Q ∈ R[X][Y]` if and only if `Q` vanishes on the whole line `X = a`. -/
theorem C_X_sub_C_dvd_iff_map_evalRingHom_eq_zero {R : Type*} [CommRing R] {Q : R[X][Y]}
    {a : R} : C (X - C a) ∣ Q ↔ Q.map (evalRingHom a) = 0 := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [coeff_map, dvd_iff_isRoot]

/-- **Bézout identity** for an irreducible `Q ∈ k[X][Y]` of positive degree in `Y` and its
derivative in `Y`, with a nonzero right-hand side in `k[X]` (a resultant). -/
theorem exists_mul_add_derivative_mul_eq_C {k : Type*} [Field k] [CharZero k] {Q : k[X][Y]}
    (hQ : Irreducible Q) (hdeg : 0 < Q.natDegree) :
    ∃ p q : k[X][Y], ∃ d : k[X], d ≠ 0 ∧ Q * p + derivative Q * q = C d := by
  set K := FractionRing k[X]
  set φ := algebraMap k[X] K
  have hdeg' : Q.natDegree ≠ 0 := hdeg.ne'
  have hinj : Function.Injective φ := IsFractionRing.injective k[X] K
  have hQK : Irreducible (Q.map φ) :=
    ((hQ.isPrimitive hdeg').irreducible_iff_irreducible_map_fraction_map).1 hQ
  have hG : derivative Q ≠ 0 := fun h ↦ hdeg' (derivative_eq_zero.1 h)
  have hndvd : ¬ Q.map φ ∣ (derivative Q).map φ := by
    intro h
    have := natDegree_le_of_dvd h ((Polynomial.map_ne_zero_iff hinj).2 hG)
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at this
    exact (natDegree_derivative_lt hdeg').not_ge this
  have hres := resultant_ne_zero _ _ ((Irreducible.coprime_iff_not_dvd hQK).2 hndvd)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  obtain ⟨p, q, -, -, e⟩ :=
    exists_mul_add_mul_eq_C_resultant Q (derivative Q) le_rfl le_rfl (Or.inl hdeg')
  exact ⟨p, q, _, fun h ↦ hres (by rw [h, map_zero]), e⟩

namespace Bivariate

section Ordered

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- A polynomial in two variables over an ordered field that is everywhere nonnegative or
everywhere nonpositive. -/
def IsSemidefinite (Q : k[X][Y]) : Prop :=
  (∀ x y, 0 ≤ Q.evalEval x y) ∨ ∀ x y, Q.evalEval x y ≤ 0

/-- An irreducible polynomial in two variables of constant sign does not vanish on a whole line
`X = a`. -/
theorem IsSemidefinite.map_evalRingHom_ne_zero {Q : k[X][Y]} (hsign : IsSemidefinite Q)
    (hQ : Irreducible Q) (a : k) : Q.map (evalRingHom a) ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := C_X_sub_C_dvd_iff_map_evalRingHom_eq_zero.2 h0
  have hnu : ¬ IsUnit (C (X - C a) : k[X][Y]) := by
    rw [isUnit_C]
    intro h
    simpa using natDegree_eq_zero_of_isUnit h
  obtain ⟨r₀, hr₀, rfl⟩ := Polynomial.isUnit_iff.mp ((hQ.isUnit_or_isUnit hr).resolve_left hnu)
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp hr₀
  have e : ∀ x y, Q.evalEval x y = (x - a) * u := by
    intro x y
    simp [hr, evalEval]
  have hu0 : u ≠ 0 := hu.ne_zero
  rcases hsign with hs | hs <;>
  · have h1 := hs (a + 1) 0
    have h2 := hs (a - 1) 0
    rw [e] at h1 h2
    rcases hu0.lt_or_gt with hu' | hu' <;> nlinarith

end Ordered

/-- At a real zero of a polynomial of constant sign, its derivative in `Y` vanishes. -/
theorem IsSemidefinite.evalEval_derivative_eq_zero {Q : ℝ[X][Y]} (hsign : IsSemidefinite Q)
    {x y : ℝ} (h : Q.evalEval x y = 0) : (derivative Q).evalEval x y = 0 := by
  rw [← map_evalRingHom_eval] at h ⊢
  rw [← derivative_map, ← Polynomial.deriv]
  rcases hsign with hs | hs
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [h, map_evalRingHom_eval]
    exact hs x z
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [h, map_evalRingHom_eval]
    exact hs x z

/-- An irreducible real polynomial in two variables of constant sign has finitely many real
zeros. -/
theorem finite_setOf_evalEval_eq_zero_of_irreducible {Q : ℝ[X][Y]} (hQ : Irreducible Q)
    (hsign : IsSemidefinite Q) : {z : ℝ × ℝ | Q.evalEval z.1 z.2 = 0}.Finite := by
  rcases Nat.eq_zero_or_pos Q.natDegree with hdeg | hdeg
  · convert Set.finite_empty
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hne := hsign.map_evalRingHom_ne_zero hQ x
    rw [eq_C_of_natDegree_eq_zero hdeg] at hne h
    simp only [Polynomial.map_C, evalEval_C] at hne h
    exact hne (by rw [coe_evalRingHom, h, map_zero])
  obtain ⟨p, q, d, hd, e⟩ := exists_mul_add_derivative_mul_eq_C hQ hdeg
  refine Set.Finite.subset (d.roots.toFinset.finite_toSet.biUnion fun x _ ↦
    (Set.finite_singleton x).prod (Q.map (evalRingHom x)).roots.toFinset.finite_toSet) ?_
  rintro ⟨x, y⟩ (h : Q.evalEval x y = 0)
  have h' := hsign.evalEval_derivative_eq_zero h
  have hdx : d.eval x = 0 := by
    have := congrArg (evalEval x y) e
    simp only [evalEval_add, evalEval_mul, evalEval_C, h, h'] at this
    simpa using this.symm
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, Set.mem_prod,
    Set.mem_singleton_iff]
  refine ⟨x, (mem_roots hd).2 hdx, rfl, ?_⟩
  rw [mem_roots (hsign.map_evalRingHom_ne_zero hQ x), IsRoot, map_evalRingHom_eval]
  exact h

/-- Evaluating the image of `p ∈ R[X][Y]` in `R[x₀, x₁]` at `x` is evaluating `p` at
`X = x 0`, `Y = x 1`. -/
theorem eval_equivMvPolynomial {R : Type*} [CommRing R] (p : R[X][Y]) (x : Fin 2 → R) :
    MvPolynomial.eval x (equivMvPolynomial R p) = p.evalEval (x 0) (x 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp_all
    | monomial m b =>
      simp [← C_mul_X_pow_eq_monomial, equivMvPolynomial, evalEval_C]

/-- Evaluating `P ∈ R[x₀, x₁]` at `x` is evaluating its preimage in `R[X][Y]` at `X = x 0`,
`Y = x 1`. -/
theorem eval_eq_evalEval_equivMvPolynomial_symm {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) (x : Fin 2 → R) :
    MvPolynomial.eval x P = ((equivMvPolynomial R).symm P).evalEval (x 0) (x 1) := by
  rw [← eval_equivMvPolynomial, AlgEquiv.apply_symm_apply]

end Bivariate

end Polynomial

namespace MvPolynomial

open Polynomial Polynomial.Bivariate
open scoped Polynomial.Bivariate

/-- An irreducible real polynomial in two variables that is everywhere nonnegative or everywhere
nonpositive has finitely many real zeros. -/
theorem finite_setOf_eval_eq_zero_of_irreducible {Q : MvPolynomial (Fin 2) ℝ} (hQ : Irreducible Q)
    (hsign : (∀ x, 0 ≤ eval x Q) ∨ ∀ x, eval x Q ≤ 0) :
    {x : Fin 2 → ℝ | eval x Q = 0}.Finite := by
  set e := (equivMvPolynomial ℝ).symm
  have hQ' : Irreducible (e Q) := (MulEquiv.irreducible_iff e.toMulEquiv).2 hQ
  have hsign' : IsSemidefinite (e Q) := by
    rcases hsign with h | h
    · exact Or.inl fun a b ↦ by simpa [e, eval_eq_evalEval_equivMvPolynomial_symm] using h ![a, b]
    · exact Or.inr fun a b ↦ by simpa [e, eval_eq_evalEval_equivMvPolynomial_symm] using h ![a, b]
  refine ((finite_setOf_evalEval_eq_zero_of_irreducible hQ' hsign').preimage
    (finTwoArrowEquiv ℝ).injective.injOn).subset fun x hx ↦ ?_
  simpa [e, eval_eq_evalEval_equivMvPolynomial_symm] using hx

/-- If every irreducible factor of a nonzero `P ∈ ℝ[x₀, x₁]` is everywhere nonnegative or
everywhere nonpositive, then the zero set of `P` is finite (the first step of Lemma 1 in the
commentary to Scottish Book Problem 148). -/
theorem finite_setOf_eval_eq_zero_of_semidefinite {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0)
    (h : ∀ Q, Irreducible Q → Q ∣ P → (∀ x, 0 ≤ eval x Q) ∨ ∀ x, eval x Q ≤ 0) :
    {x : Fin 2 → ℝ | eval x P = 0}.Finite := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  refine ((UniqueFactorizationMonoid.factors P).toFinset.finite_toSet.biUnion
    (t := fun Q ↦ {x : Fin 2 → ℝ | eval x Q = 0}) fun Q hQ ↦ ?_).subset fun x hx ↦ ?_
  · rw [Finset.mem_coe, Multiset.mem_toFinset] at hQ
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor Q hQ
    exact finite_setOf_eval_eq_zero_of_irreducible hirr
      (h Q hirr (UniqueFactorizationMonoid.dvd_of_mem_factors hQ))
  · rw [Set.mem_ofPred_eq, ← hu, map_mul] at hx
    have h0 := (mul_eq_zero.1 hx).resolve_right (u.isUnit.map (eval x)).ne_zero
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨Q, hQ, hQ0⟩ := h0
    simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨Q, hQ, hQ0⟩

/-- **Auerbach's criterion in the plane, sufficiency** (Lemma 1 of the second-edition
commentary to Scottish Book Problem 148): if every irreducible factor of a nonzero
`P ∈ ℝ[x₀, x₁]` is everywhere nonnegative or everywhere nonpositive, then the complement of its
real zero set is path-connected. -/
theorem isPathConnected_setOf_eval_ne_zero_of_semidefinite {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ≠ 0)
    (h : ∀ Q, Irreducible Q → Q ∣ P → (∀ x, 0 ≤ eval x Q) ∨ ∀ x, eval x Q ≤ 0) :
    IsPathConnected {x : Fin 2 → ℝ | eval x P ≠ 0} := by
  have := (finite_setOf_eval_eq_zero_of_semidefinite hP h).countable
    |>.isPathConnected_compl_of_one_lt_rank (E := Fin 2 → ℝ) (by rw [rank_fin_fun]; norm_num)
  convert this using 1
  ext x
  simp

end MvPolynomial
