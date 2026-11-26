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

public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
/-!
# Bertini-type theorem, step 4: specialization of the parameter

Lemma BN of the Bertini argument (one-parameter Bertini-Noether). Reducibility of a
polynomial of total degree `d` over a field is expressed by `SplitsBelow d`: it is a product of
two polynomials of total degree `< d`. This file proves that `SplitsBelow`

* is equivalent to reducibility over a field (`splitsBelow_of_not_irreducible`,
  `not_irreducible_of_splitsBelow`);
* passes to field extensions (`SplitsBelow.map`);
* descends from an extension field to an algebraically closed field (`SplitsBelow.descend`):
  the coefficients of the two factors generate a finitely generated algebra over which the
  polynomial already splits (`coeff_mem_adjoin_of_coeffs_subset`, `SplitsBelow.exists_fg`), and
  this algebra has a point (`exists_point`, from Zariski's lemma on finitely generated field
  extensions) along which the splitting specializes (`SplitsBelow.of_algHom`);
* holds over a field containing `K[t]` as soon as it holds for infinitely many specializations
  `t ↦ t₀` (`exists_splitsBelow_of_infinite`, through an ultrapower of `K`; the specializations
  are packed into one polynomial by `pack`), whence the one-parameter Bertini-Noether theorem
  `finite_not_irreducible`.
-/

@[expose] public section

namespace Bertini

open MvPolynomial

variable {σ : Type*}

/-- `P` is a product of two polynomials of total degree `< d`. -/
def SplitsBelow {L : Type*} [CommSemiring L] (d : ℕ) (P : MvPolynomial σ L) : Prop :=
  ∃ A B : MvPolynomial σ L, A * B = P ∧ A.totalDegree < d ∧ B.totalDegree < d

lemma totalDegree_map_le' {L L' : Type*} [CommSemiring L] [CommSemiring L'] (f : L →+* L')
    (P : MvPolynomial σ L) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma totalDegree_map_inj {L L' : Type*} [CommSemiring L] [CommSemiring L'] (f : L →+* L')
    (hf : Function.Injective f) (P : MvPolynomial σ L) :
    (map f P).totalDegree = P.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective _ hf]

section field

variable {L : Type*} [Field L]

/-- A polynomial of total degree zero over a field is zero or a unit. -/
lemma isUnit_of_totalDegree_eq_zero {A : MvPolynomial σ L} (hA : A ≠ 0)
    (h : A.totalDegree = 0) : IsUnit A := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [isUnit_iff_eq_C_of_isReduced]
  refine ⟨A.coeff 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hA ?_, h⟩
  rw [h, h0, C_0]

/-- Over a field, a polynomial of positive total degree that is not irreducible is a product of
two polynomials of smaller total degree. -/
theorem splitsBelow_of_not_irreducible (P : MvPolynomial σ L) (hd : 0 < P.totalDegree)
    (h : ¬ Irreducible P) : SplitsBelow P.totalDegree P := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hd; exact lt_irrefl _ hd
  have hPu : ¬ IsUnit P := fun hu ↦ by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hr, totalDegree_C] at hd
    exact lt_irrefl _ hd
  rw [irreducible_iff] at h
  push Not at h
  obtain ⟨A, B, hAB, hA, hB⟩ := h hPu
  have hA0 : A ≠ 0 := fun h0 ↦ hP0 (by rw [hAB, h0, zero_mul])
  have hB0 : B ≠ 0 := fun h0 ↦ hP0 (by rw [hAB, h0, mul_zero])
  have hdeg : P.totalDegree = A.totalDegree + B.totalDegree := by
    rw [hAB, totalDegree_mul_of_isDomain hA0 hB0]
  have hA1 : 0 < A.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hA (isUnit_of_totalDegree_eq_zero hA0 h0)
  have hB1 : 0 < B.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hB (isUnit_of_totalDegree_eq_zero hB0 h0)
  exact ⟨A, B, hAB.symm, by omega, by omega⟩

/-- Over a field, a product of two polynomials of smaller total degree is not irreducible. -/
theorem not_irreducible_of_splitsBelow (P : MvPolynomial σ L)
    (h : SplitsBelow P.totalDegree P) : ¬ Irreducible P := by
  obtain ⟨A, B, hAB, hA, hB⟩ := h
  intro hirr
  rcases hirr.isUnit_or_isUnit hAB.symm with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := totalDegree_mul A B
    rw [hAB, hr, totalDegree_C, zero_add] at this
    omega
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := totalDegree_mul A B
    rw [hAB, hr, totalDegree_C, add_zero] at this
    omega

end field

/-- `SplitsBelow` passes to the image under a ring homomorphism. -/
theorem SplitsBelow.map {L L' : Type*} [CommSemiring L] [CommSemiring L'] (f : L →+* L') {d : ℕ}
    {P : MvPolynomial σ L} (h : SplitsBelow d P) : SplitsBelow d (MvPolynomial.map f P) := by
  obtain ⟨A, B, hAB, hA, hB⟩ := h
  exact ⟨MvPolynomial.map f A, MvPolynomial.map f B, by rw [← map_mul, hAB],
    lt_of_le_of_lt (totalDegree_map_le' f A) hA, lt_of_le_of_lt (totalDegree_map_le' f B) hB⟩

/-- A nontrivial finitely generated algebra over an algebraically closed field has a point. -/
theorem exists_point {L : Type*} [Field L] [IsAlgClosed L] (A : Type*) [CommRing A]
    [Nontrivial A] [Algebra L A] [Algebra.FiniteType L A] : Nonempty (A →ₐ[L] L) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have hft : Algebra.FiniteType L (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L m) (Ideal.Quotient.mkₐ_surjective L m)
  have hfin : Module.Finite L (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ m)
  have hbij : Function.Bijective (algebraMap L (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : L ≃ₐ[L] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId L (A ⧸ m)) hbij
  exact ⟨(e.symm : A ⧸ m →ₐ[L] L).comp (Ideal.Quotient.mkₐ L m)⟩

/-- A polynomial whose coefficients lie in a subalgebra comes from a polynomial over it. -/
lemma exists_lift {L L' : Type*} [CommRing L] [CommRing L'] [Algebra L L'] (S : Subalgebra L L')
    (A' : MvPolynomial σ L') (h : ∀ m, A'.coeff m ∈ S) :
    ∃ A : MvPolynomial σ S, MvPolynomial.map (algebraMap S L') A = A' := by
  refine ⟨∑ m ∈ A'.support, monomial m ⟨A'.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact support_sum_monomial_coeff A'

/-- The coefficients of a polynomial whose coefficients lie in a finite set `s` lie in the
subalgebra generated by `s`. -/
lemma coeff_mem_adjoin_of_coeffs_subset {R L' : Type*} [CommSemiring R] [CommSemiring L']
    [Algebra R L'] {s : Finset L'} {Q : MvPolynomial σ L'} (hQ : Q.coeffs ⊆ s) (m : σ →₀ ℕ) :
    Q.coeff m ∈ Algebra.adjoin R (s : Set L') := by
  by_cases hm : m ∈ Q.support
  · exact Algebra.subset_adjoin
      (Finset.mem_coe.mpr (hQ (coeff_mem_coeffs m (mem_support_iff.mp hm))))
  · rw [notMem_support_iff.mp hm]; exact zero_mem _

/-- If the image of `P` in an `L`-algebra `L'` splits below `d`, then so does its image in some
finitely generated subalgebra of `L'`: the one generated by the coefficients of the factors. -/
theorem SplitsBelow.exists_fg {L L' : Type*} [CommRing L] [CommRing L'] [Algebra L L'] {d : ℕ}
    {P : MvPolynomial σ L} (h : SplitsBelow d (MvPolynomial.map (algebraMap L L') P)) :
    ∃ S : Subalgebra L L', S.FG ∧ SplitsBelow d (MvPolynomial.map (algebraMap L S) P) := by
  classical
  obtain ⟨A', B', hAB, hA, hB⟩ := h
  set S : Subalgebra L L' := Algebra.adjoin L ((A'.coeffs ∪ B'.coeffs : Finset L') : Set L')
  obtain ⟨A, hA'⟩ := exists_lift S A' (coeff_mem_adjoin_of_coeffs_subset Finset.subset_union_left)
  obtain ⟨B, hB'⟩ := exists_lift S B' (coeff_mem_adjoin_of_coeffs_subset Finset.subset_union_right)
  have hinj : Function.Injective (algebraMap S L') := Subtype.val_injective
  refine ⟨S, Subalgebra.fg_adjoin_finset _, A, B, map_injective _ hinj ?_, ?_, ?_⟩
  · rw [map_mul, hA', hB', hAB, map_map]
    rfl
  · rwa [← totalDegree_map_inj _ hinj A, hA']
  · rwa [← totalDegree_map_inj _ hinj B, hB']

/-- If the image of `P` in an `L`-algebra `A` splits below `d` and `A` has an `L`-point, then `P`
splits below `d`. -/
theorem SplitsBelow.of_algHom {L A : Type*} [CommSemiring L] [CommSemiring A] [Algebra L A]
    (φ : A →ₐ[L] L) {d : ℕ} {P : MvPolynomial σ L}
    (h : SplitsBelow d (MvPolynomial.map (algebraMap L A) P)) : SplitsBelow d P := by
  have := h.map (φ : A →+* L)
  rwa [map_map, AlgHom.comp_algebraMap, Algebra.algebraMap_self, map_id] at this

/-- **Descent.** If `P` over an algebraically closed field `L` splits over an extension field,
then it splits over `L`. -/
theorem SplitsBelow.descend {L L' : Type*} [Field L] [IsAlgClosed L] [Field L'] (f : L →+* L')
    {d : ℕ} {P : MvPolynomial σ L} (h : SplitsBelow d (MvPolynomial.map f P)) :
    SplitsBelow d P := by
  let := f.toAlgebra
  obtain ⟨S, hfg, hS⟩ := SplitsBelow.exists_fg (L' := L') h
  have := (Subalgebra.fg_iff_finiteType S).mp hfg
  obtain ⟨φ⟩ := exists_point (L := L) S
  exact hS.of_algHom φ

/-- For finitely many variables there are finitely many monomials of bounded degree. -/
lemma finite_monomials [Finite σ] (d : ℕ) : {m : σ →₀ ℕ | (m.sum fun _ e ↦ e) ≤ d}.Finite := by
  cases nonempty_fintype σ
  refine Set.Finite.subset (Set.finite_range
    (fun f : σ → Fin (d + 1) ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (f i : ℕ))) ?_
  intro m hm
  have hle : ∀ i, m i < d + 1 := fun i ↦ by
    have h1 : m i ≤ ∑ j, m j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (m.sum fun _ e ↦ e) = ∑ j, m j := Finsupp.sum_fintype _ _ fun _ ↦ rfl
    have h3 : (m.sum fun _ e ↦ e) ≤ d := hm
    omega
  refine ⟨fun i ↦ ⟨m i, hle i⟩, ?_⟩
  ext i
  simp

section pack

variable {R : Type*} [CommSemiring R] {T : Type*}

/-- A family `C` of polynomials, indexed by `T`, packed into one polynomial with coefficients in
`T → R`, keeping the monomials in `S`. -/
noncomputable def pack (S : Finset (σ →₀ ℕ)) (C : T → MvPolynomial σ R) :
    MvPolynomial σ (T → R) :=
  ∑ m ∈ S, monomial m fun t ↦ (C t).coeff m

open Classical in
/-- The coefficients of a packed family. -/
lemma coeff_pack (S : Finset (σ →₀ ℕ)) (C : T → MvPolynomial σ R) (m : σ →₀ ℕ) :
    (pack S C).coeff m = if m ∈ S then fun t ↦ (C t).coeff m else 0 := by
  simp only [pack, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']

/-- The `t`-th projection of a packed family is its `t`-th member. -/
lemma map_pack (S : Finset (σ →₀ ℕ)) (C : T → MvPolynomial σ R) {t : T}
    (hS : (C t).support ⊆ S) :
    MvPolynomial.map (Pi.evalRingHom (fun _ : T ↦ R) t) (pack S C) = C t := by
  classical
  ext m
  rw [coeff_map, coeff_pack]
  split_ifs with hm
  · rfl
  · exact (notMem_support_iff.mp fun h ↦ hm (hS h)).symm

/-- Polynomials over `T → R` are determined by their projections. -/
lemma eq_of_forall_map_evalRingHom_eq {P Q : MvPolynomial σ (T → R)}
    (h : ∀ t, MvPolynomial.map (Pi.evalRingHom (fun _ : T ↦ R) t) P =
      MvPolynomial.map (Pi.evalRingHom (fun _ : T ↦ R) t) Q) : P = Q := by
  ext m t
  simpa [coeff_map] using congrArg (coeff m) (h t)

/-- The image of a packed family in the germs along a filter has total degree `< d` if all its
members do. -/
lemma totalDegree_map_pack_lt (l : Filter T) (S : Finset (σ →₀ ℕ)) (C : T → MvPolynomial σ R)
    {d : ℕ} (hd : 0 < d) (hC : ∀ t, (C t).totalDegree < d) :
    (MvPolynomial.map (Filter.Germ.coeRingHom l) (pack S C)).totalDegree < d := by
  classical
  rw [totalDegree, Finset.sup_lt_iff hd]
  intro m hm
  have h1 : (pack S C).coeff m ≠ 0 := fun h0 ↦ by
    rw [mem_support_iff, coeff_map, h0, map_zero] at hm
    exact hm rfl
  rw [coeff_pack] at h1
  split_ifs at h1
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h1
    exact (le_totalDegree (mem_support_iff.mpr ht)).trans_lt (hC t)
  · exact absurd rfl h1

end pack

section generic

open scoped Polynomial

universe u

variable {K : Type u} [Field K]

/-- Evaluation of polynomials at the points of an infinite set `T`, followed by the passage to
germs along the hyperfilter of `T`, is injective. -/
lemma injective_coeRingHom_comp_pi_evalRingHom (T : Set K) [Infinite T] :
    Function.Injective ((Filter.Germ.coeRingHom ((Filter.hyperfilter T : Ultrafilter T) :
      Filter T)).comp (RingHom.pi fun t : T ↦ Polynomial.evalRingHom (t : K))) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have h1 : (fun t : T ↦ p.eval (t : K)) =ᶠ[(Filter.hyperfilter T : Filter T)] 0 :=
    Filter.Germ.coe_eq.mp hp
  have hK : {x : K | p.eval x = 0}.Finite :=
    (Multiset.finite_toSet p.roots).subset fun x hx ↦ (Polynomial.mem_roots hp0).mpr hx
  exact Filter.notMem_hyperfilter_of_finite (hK.preimage Subtype.val_injective.injOn) h1

/-- **Generic splitting.** If the specializations `G(t₀)` split below the total degree of `G`
for infinitely many `t₀`, then `G` splits over a field containing `K[t]`
(an ultrapower of `K`). -/
theorem exists_splitsBelow_of_infinite [Finite σ] (G : MvPolynomial σ K[X]) (T : Set K)
    (hT : T.Infinite)
    (h : ∀ t₀ ∈ T, SplitsBelow G.totalDegree (MvPolynomial.map (Polynomial.evalRingHom t₀) G)) :
    ∃ (Ω' : Type u) (_ : Field Ω') (j : K[X] →+* Ω'), Function.Injective j ∧
      SplitsBelow G.totalDegree (MvPolynomial.map j G) := by
  classical
  have hinf : Infinite T := hT.to_subtype
  choose A B hAB hA hB using fun t : T ↦ h t.1 t.2
  set d := G.totalDegree
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (hA (Classical.arbitrary T))
  set S := (finite_monomials (σ := σ) d).toFinset
  have hS : ∀ (C : T → MvPolynomial σ K), (∀ t, (C t).totalDegree < d) → ∀ t, (C t).support ⊆ S :=
    fun C hC t m hm ↦ (finite_monomials d).mem_toFinset.mpr ((le_totalDegree hm).trans (hC t).le)
  set ev : K[X] →+* (T → K) := RingHom.pi fun t : T ↦ Polynomial.evalRingHom (t : K)
  have hprod : pack S A * pack S B = MvPolynomial.map ev G :=
    eq_of_forall_map_evalRingHom_eq fun t ↦ by
      rw [map_mul, map_pack S A (hS A hA t), map_pack S B (hS B hB t), hAB t, map_map]
      rfl
  set π := Filter.Germ.coeRingHom (R := K) ((Filter.hyperfilter T : Ultrafilter T) : Filter T)
  exact ⟨_, inferInstance, π.comp ev, injective_coeRingHom_comp_pi_evalRingHom T,
    MvPolynomial.map π (pack S A), MvPolynomial.map π (pack S B),
    by rw [← map_mul, hprod, map_map], totalDegree_map_pack_lt _ S A hd0 hA,
    totalDegree_map_pack_lt _ S B hd0 hB⟩

/-- For all but finitely many `t₀`, the specialization `G(t₀)` keeps the total degree of `G`. -/
lemma finite_totalDegree_map_evalRingHom_lt {G : MvPolynomial σ K[X]} (hG : G ≠ 0) :
    {t₀ : K |
      (MvPolynomial.map (Polynomial.evalRingHom t₀) G).totalDegree < G.totalDegree}.Finite := by
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    fun s ↦ s.sum fun _ e ↦ e
  have hc : G.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  refine (Multiset.finite_toSet (G.coeff m).roots).subset fun t₀ ht ↦ ?_
  refine (Polynomial.mem_roots hc).mpr ?_
  by_contra hne
  have hm' : m ∈ (MvPolynomial.map (Polynomial.evalRingHom t₀) G).support := by
    rw [MvPolynomial.mem_support_iff, coeff_map]
    exact hne
  exact absurd ht (not_lt.mpr (hmd ▸ le_totalDegree hm'))

/-- If `G` is irreducible over an algebraically closed field `Ω` algebraic over `K[t]`, then `G`
does not split below its total degree over any field containing `K[t]`. -/
theorem not_splitsBelow_of_irreducible_map (G : MvPolynomial σ K[X])
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K[X] Ω] [Algebra.IsAlgebraic K[X] Ω]
    (hinj : Function.Injective (algebraMap K[X] Ω))
    (hirr : Irreducible (MvPolynomial.map (algebraMap K[X] Ω) G))
    {Ω' : Type*} [Field Ω'] {j : K[X] →+* Ω'} (hj : Function.Injective j) :
    ¬ SplitsBelow G.totalDegree (MvPolynomial.map j G) := by
  intro hsplit
  let j'' : K[X] →+* AlgebraicClosure Ω' := (algebraMap Ω' (AlgebraicClosure Ω')).comp j
  let _ : Algebra K[X] (AlgebraicClosure Ω') := j''.toAlgebra
  have : FaithfulSMul K[X] Ω := (faithfulSMul_iff_algebraMap_injective K[X] Ω).mpr hinj
  have : FaithfulSMul K[X] (AlgebraicClosure Ω') :=
    (faithfulSMul_iff_algebraMap_injective K[X] (AlgebraicClosure Ω')).mpr
      ((algebraMap Ω' (AlgebraicClosure Ω')).injective.comp hj)
  let ι : Ω →ₐ[K[X]] AlgebraicClosure Ω' := IsAlgClosed.lift
  have hcomp : j'' = (ι : Ω →+* AlgebraicClosure Ω').comp (algebraMap K[X] Ω) :=
    RingHom.ext fun p ↦ (ι.commutes p).symm
  have h4 : SplitsBelow G.totalDegree (MvPolynomial.map (ι : Ω →+* AlgebraicClosure Ω')
      (MvPolynomial.map (algebraMap K[X] Ω) G)) := by
    have := hsplit.map (algebraMap Ω' (AlgebraicClosure Ω'))
    rw [MvPolynomial.map_map, ← hcomp]
    rwa [MvPolynomial.map_map] at this
  have h6 := h4.descend (ι : Ω →+* AlgebraicClosure Ω')
  rw [← totalDegree_map_inj _ hinj G] at h6
  exact not_irreducible_of_splitsBelow _ h6 hirr

/-- **Bertini-Noether in one parameter.** Let `G` be a polynomial in finitely many variables with
coefficients in `K[t]`, and let `Ω` be an algebraically closed field, algebraic over `K[t]`. If
`G` is irreducible over `Ω`, then the specialization `G(t₀)` is irreducible over `K` for all but
finitely many `t₀ ∈ K`. -/
theorem finite_not_irreducible [Finite σ] (G : MvPolynomial σ K[X])
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra K[X] Ω] [Algebra.IsAlgebraic K[X] Ω]
    (hinj : Function.Injective (algebraMap K[X] Ω))
    (hirr : Irreducible (MvPolynomial.map (algebraMap K[X] Ω) G)) :
    {t₀ : K | ¬ Irreducible (MvPolynomial.map (Polynomial.evalRingHom t₀) G)}.Finite := by
  set d := G.totalDegree with hd
  have hd0 : 0 < d := by
    rw [hd, ← totalDegree_map_inj _ hinj G, Nat.pos_iff_ne_zero]
    exact fun h0 ↦ hirr.not_isUnit (isUnit_of_totalDegree_eq_zero hirr.ne_zero h0)
  have hG0 : G ≠ 0 := fun h ↦ by rw [hd, h, totalDegree_zero] at hd0; exact lt_irrefl _ hd0
  -- the reducible fibres of full degree
  have h2 : {t₀ : K | (MvPolynomial.map (Polynomial.evalRingHom t₀) G).totalDegree = d ∧
      ¬ Irreducible (MvPolynomial.map (Polynomial.evalRingHom t₀) G)}.Finite := by
    by_contra hinf
    obtain ⟨Ω', _, j, hj, hsplit⟩ := exists_splitsBelow_of_infinite G _ hinf fun t₀ ht ↦ by
      have h3 := splitsBelow_of_not_irreducible _ (by rw [ht.1]; exact hd0) ht.2
      rwa [ht.1] at h3
    exact not_splitsBelow_of_irreducible_map G Ω hinj hirr hj hsplit
  refine ((finite_totalDegree_map_evalRingHom_lt hG0).union h2).subset fun t₀ ht ↦ ?_
  rcases (totalDegree_map_le' (Polynomial.evalRingHom t₀) G).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, ht⟩

end generic

end Bertini
