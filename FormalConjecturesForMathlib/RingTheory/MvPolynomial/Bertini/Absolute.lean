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

public import Mathlib.Algebra.Algebra.IsSimpleRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
/-!
# Bertini-type theorem, step 3: absolute irreducibility

Lemma AI of the Bertini argument. If the field `k` is algebraically closed in `M`, then
polynomials irreducible over `k` stay irreducible over `M` (`irreducible_map_of_algClosedIn`):
the coefficients of a monic factor are integral over `k`. With the compositum of `M` and a finite
extension of `k` (`exists_compositum`, via the degree count
`finrank_le_natDegree_minpoly_adjoin_root` in `M[X] / (p)`) and descent of a monic factorization
to a finite extension (`exists_finiteDimensional_monic_factors`, via the monic lifts
`exists_monic_lift_of_coeffs_subset` and `lifts_map_of_coeffs_subset` and the change of rings
`map_map_algebraMap_intermediateField`) this gives a factor of full degree
(`le_natDegree_or_le_natDegree_of_mul_eq_map`) and absolute irreducibility over function fields
(`irreducible_map_of_algClosedIn_functionField`).

General field theory used on the way:
* `IntermediateField.finrank_adjoin_simple_le_natDegree`,
  `IntermediateField.natDegree_minpoly_le_of_coeff_mem`: degree bounds by vanishing polynomials;
* `Module.finrank_le_finrank_of_finrank_le_finrank`: degree count in two towers;
* `AdjoinRoot.aeval_root_map`: `p` vanishes at the root of its image in `S[X] / (p)`;
* `AdjoinRoot.adjoin_root_adjoin_algebraMap_eq_top`: `M[X]/(f) = Q(root f)(η)` when `M = Q(η)`;
* `PowerBasis.lift_mem_adjoin_simple`: a power-basis lift sending the generator to `θ` lands
  in `Q(θ)`;
* `MvPolynomial.eval₂Hom_comp_map_of_comp_eq`: evaluation after `MvPolynomial.map f` is a given
  ring homomorphism;
* `Polynomial.eval_map_eq_zero_or_of_mul_eq_map`: a root of `G` is a root of one factor;
* `Polynomial.coeff_map_eval₂Hom_mem_closure`: coefficients after evaluation lie in the generated
  subfield.
-/

@[expose] public section

namespace Bertini

open Polynomial

variable {k M : Type*} [Field k] [Field M] [Algebra k M]

/-- If `k` is algebraically closed in `M`, a monic irreducible polynomial over `k` stays
irreducible over `M`. -/
theorem irreducible_map_of_algClosedIn
    (hk : ∀ w : M, IsAlgebraic k w → w ∈ (algebraMap k M).range)
    {p : k[X]} (hm : p.Monic) (hp : Irreducible p) : Irreducible (p.map (algebraMap k M)) := by
  have hinj : Function.Injective (algebraMap k M) := (algebraMap k M).injective
  have hlift : ∀ f : M[X], f.Monic → f ∣ p.map (algebraMap k M) →
      ∃ f₀ : k[X], f₀.map (algebraMap k M) = f ∧ f₀.natDegree = f.natDegree ∧ f₀.Monic := by
    intro f hf hdvd
    have h1 := integralClosure.mem_lifts_of_monic_of_dvd_map M hm hf hdvd
    refine lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts f).mpr fun n ↦ ?_) hf
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts f).mp h1 n
    have hc' : IsAlgebraic k (f.coeff n) := by
      rw [← hc]
      exact (c.2 : IsIntegral k (c : M)).isAlgebraic
    exact hk _ hc'
  rw [(hm.map _).irreducible_iff_natDegree]
  refine ⟨fun h1 ↦ hp.not_isUnit ?_, fun f g hf hg hfg ↦ ?_⟩
  · have : p = 1 := map_injective _ hinj (by rw [h1, Polynomial.map_one])
    rw [this]; exact isUnit_one
  · obtain ⟨f₀, hf₀, hdf, hmf⟩ := hlift f hf ⟨g, hfg.symm⟩
    obtain ⟨g₀, hg₀, hdg, hmg⟩ := hlift g hg ⟨f, by rw [← hfg, mul_comm]⟩
    have hprod : f₀ * g₀ = p := map_injective _ hinj (by rw [Polynomial.map_mul, hf₀, hg₀, hfg])
    rcases (hm.irreducible_iff_natDegree.mp hp).2 f₀ g₀ hmf hmg hprod with h | h
    · exact Or.inl (hdf ▸ h)
    · exact Or.inr (hdg ▸ h)

section compositum

open IntermediateField

/-- The degree of `F⟮x⟯` over `F` is at most the degree of any nonzero polynomial over `F` that
vanishes at `x`. -/
theorem _root_.IntermediateField.finrank_adjoin_simple_le_natDegree {F L : Type*} [Field F]
    [Field L] [Algebra F L] {x : L} (hx : IsIntegral F x) {p : F[X]} (hp : p ≠ 0)
    (h : aeval x p = 0) : Module.finrank F F⟮x⟯ ≤ p.natDegree := by
  rw [adjoin.finrank hx]
  exact natDegree_le_of_dvd (minpoly.dvd F x h) hp

/-- The minimal polynomial of `x` over an intermediate field `K` has degree at most the degree of
any nonzero polynomial with coefficients in `K` that vanishes at `x`. -/
theorem _root_.IntermediateField.natDegree_minpoly_le_of_coeff_mem {F L : Type*} [Field F]
    [Field L] [Algebra F L] (K : IntermediateField F L) {x : L} {P : L[X]} (hP : P ≠ 0)
    (hc : ∀ i, P.coeff i ∈ K) (h : P.eval x = 0) : (minpoly K x).natDegree ≤ P.natDegree := by
  have hlift : P ∈ lifts (algebraMap K L) :=
    (lifts_iff_coeff_lifts P).mpr fun n ↦ ⟨⟨P.coeff n, hc n⟩, rfl⟩
  obtain ⟨P', hP'⟩ := (mem_lifts P).mp hlift
  have hP'0 : P' ≠ 0 := fun h0 ↦ hP (by rw [← hP', h0, Polynomial.map_zero])
  have hroot : aeval x P' = 0 := by rw [aeval_def, eval₂_eq_eval_map, hP']; exact h
  calc (minpoly K x).natDegree ≤ P'.natDegree := natDegree_le_of_dvd (minpoly.dvd K x hroot) hP'0
    _ = P.natDegree := by rw [← hP', natDegree_map]

/-- **Degree count in two towers.** If `F ⊆ K₁ ⊆ L` and `F ⊆ K₂ ⊆ L` with `L / K₁` finite and
`[K₂ : F] ≤ [L : K₁]`, then `[K₁ : F] ≤ [L : K₂]`. -/
theorem _root_.Module.finrank_le_finrank_of_finrank_le_finrank {F K₁ K₂ L : Type*} [Field F]
    [Field K₁] [Field K₂] [Field L] [Algebra F K₁] [Algebra F K₂] [Algebra F L] [Algebra K₁ L]
    [Algebra K₂ L] [IsScalarTower F K₁ L] [IsScalarTower F K₂ L] [FiniteDimensional K₁ L]
    (h : Module.finrank F K₂ ≤ Module.finrank K₁ L) :
    Module.finrank F K₁ ≤ Module.finrank K₂ L := by
  refine Nat.le_of_mul_le_mul_right ?_ (Module.finrank_pos (R := K₁) (M := L))
  rw [Module.finrank_mul_finrank, ← Module.finrank_mul_finrank F K₂ L, mul_comm]
  exact Nat.mul_le_mul_left _ h

/-- The root of `f` adjoined to `M = Q⟮η⟯` generates `AdjoinRoot f` over `Q` together with `η`. -/
theorem _root_.AdjoinRoot.adjoin_root_adjoin_algebraMap_eq_top {Q M : Type*} [Field Q] [Field M]
    [Algebra Q M] (f : M[X]) [Fact (Irreducible f)] {η : M} (hη : Q⟮η⟯ = ⊤) :
    Q⟮AdjoinRoot.root f⟯⟮algebraMap M (AdjoinRoot f) η⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hMT : ∀ m : M, algebraMap M (AdjoinRoot f) m ∈
      Q⟮AdjoinRoot.root f⟯⟮algebraMap M (AdjoinRoot f) η⟯ := by
    intro m
    have hle : Q⟮η⟯ ≤ (Q⟮AdjoinRoot.root f⟯⟮algebraMap M (AdjoinRoot f) η⟯.restrictScalars Q).comap
        (IsScalarTower.toAlgHom Q M (AdjoinRoot f)) := by
      rw [adjoin_simple_le_iff]
      exact mem_adjoin_simple_self _ _
    exact hle (by rw [hη]; exact mem_top)
  have hθ : AdjoinRoot.root f ∈ Q⟮AdjoinRoot.root f⟯⟮algebraMap M (AdjoinRoot f) η⟯ :=
    IntermediateField.algebraMap_mem _ (⟨_, mem_adjoin_simple_self Q _⟩ : Q⟮AdjoinRoot.root f⟯)
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ ↦ by rw [Algebra.smul_def]; exact mul_mem (hMT _) (pow_mem hθ i)

/-- The image of a power-basis lift `E → L` sending the generator to `θ` lies in `Q⟮θ⟯` for every
intermediate field `k ⊆ Q ⊆ L`. -/
theorem _root_.PowerBasis.lift_mem_adjoin_simple {k Q E L : Type*} [Field k] [Field Q] [Field E]
    [Field L] [Algebra k Q] [Algebra Q L] [Algebra k L] [IsScalarTower k Q L] [Algebra k E]
    (pb : PowerBasis k E) (θ : L) (hθ : aeval θ (minpoly k pb.gen) = 0) (e : E) :
    pb.lift θ hθ e ∈ Q⟮θ⟯ := by
  obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' e
  rw [← aeval_algHom_apply, pb.lift_gen, aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k Q]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self Q θ) i)

universe v

variable {Q E : Type*} {M' : Type v} [Field Q] [Field M'] [Field E] [CharZero k]
  [Algebra k Q] [Algebra Q M'] [Algebra k M'] [IsScalarTower k Q M'] [Algebra k E]
  [FiniteDimensional Q M'] [FiniteDimensional k E]

/-- A polynomial `p` over `R` vanishes at the adjoined root of its image over an `R`-algebra `S`. -/
theorem _root_.AdjoinRoot.aeval_root_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : R[X]) : aeval (AdjoinRoot.root (p.map (algebraMap R S))) p = 0 := by
  rw [← aeval_map_algebraMap S, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

omit [CharZero k] in
/-- **Degree count for `M[X] / (p)`.** Let `k ⊆ Q ⊆ M` with `M = Q(η)` finite over `Q`, and let
`p` be a polynomial over `k` irreducible over `M`, with root `θ` in `N = M[X] / (p)`. Then `[M : Q]`
is at most the degree of `η` over `Q(θ)`: in the towers `Q ⊆ M ⊆ N` and `Q ⊆ Q(θ) ⊆ N = Q(θ)(η)`
we have `[Q(θ) : Q] ≤ deg p = [N : M]`. -/
theorem finrank_le_natDegree_minpoly_adjoin_root {p : k[X]}
    [Fact (Irreducible (p.map (algebraMap k M')))] {η : M'} (hη : Q⟮η⟯ = ⊤) :
    Module.finrank Q M' ≤ (minpoly Q⟮AdjoinRoot.root (p.map (algebraMap k M'))⟯
      (algebraMap M' (AdjoinRoot (p.map (algebraMap k M'))) η)).natDegree := by
  have hp : p.map (algebraMap k M') ≠ 0 := (Fact.out : Irreducible (p.map _)).ne_zero
  have hfin : FiniteDimensional M' (AdjoinRoot (p.map (algebraMap k M'))) :=
    (AdjoinRoot.powerBasis hp).finite
  have hfinQ : FiniteDimensional Q (AdjoinRoot (p.map (algebraMap k M'))) :=
    Module.Finite.trans M' _
  rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral _),
    AdjoinRoot.adjoin_root_adjoin_algebraMap_eq_top _ hη, finrank_top']
  refine Module.finrank_le_finrank_of_finrank_le_finrank ?_
  rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  refine finrank_adjoin_simple_le_natDegree (Algebra.IsIntegral.isIntegral _)
    ((Polynomial.map_ne_zero_iff (algebraMap k Q).injective).mpr (by simpa using hp)) ?_ |>.trans ?_
  · rw [aeval_map_algebraMap]; exact AdjoinRoot.aeval_root_map p
  · rw [natDegree_map, natDegree_map]

/-- **Compositum with a finite extension.** Let `k ⊆ Q ⊆ M` be fields of characteristic zero with
`M = Q(η)` finite over `Q` and `k` algebraically closed in `M`, and let `E / k` be finite. Then
there is a field `N` containing `M` and `E` (over `k`) such that `η` is not a root of any nonzero
polynomial of degree `< [M : Q]` with coefficients in the field generated by `Q` and `E`.

We take `N = M[X] / (p)` for the minimal polynomial `p` of a primitive element of `E / k`; `p`
stays irreducible over `M`, so `[M : Q]` is at most the degree of `η` over `Q(θ)` for the root `θ`
of `p` (`finrank_le_natDegree_minpoly_adjoin_root`), and `Q(θ)` contains `Q` and `E`. -/
theorem exists_compositum
    (hk : ∀ w : M', IsAlgebraic k w → w ∈ (algebraMap k M').range)
    (η : M') (hη : Q⟮η⟯ = ⊤) :
    ∃ (N : Type v) (_ : Field N) (fM : M' →+* N) (fE : E →+* N),
      (∀ c : k, fM (algebraMap k M' c) = fE (algebraMap k E c)) ∧
      ∀ P : N[X], P ≠ 0 →
        (∀ i, P.coeff i ∈ Subfield.closure
          (Set.range (fM.comp (algebraMap Q M')) ∪ Set.range fE)) →
        P.eval (fM η) = 0 → Module.finrank Q M' ≤ P.natDegree := by
  let pb := Field.powerBasisOfFiniteOfSeparable k E
  have hint : IsIntegral k pb.gen := Algebra.IsIntegral.isIntegral _
  have : Fact (Irreducible ((minpoly k pb.gen).map (algebraMap k M'))) :=
    ⟨irreducible_map_of_algClosedIn hk (minpoly.monic hint) (minpoly.irreducible hint)⟩
  let fE := pb.lift _ (AdjoinRoot.aeval_root_map (S := M') (minpoly k pb.gen))
  refine ⟨_, inferInstance, algebraMap M' _, fE.toRingHom, fun c ↦ ?_, fun P hP0 hc hPη ↦ ?_⟩
  · rw [← IsScalarTower.algebraMap_apply k M']
    exact (fE.commutes c).symm
  refine (finrank_le_natDegree_minpoly_adjoin_root hη).trans
    (natDegree_minpoly_le_of_coeff_mem _ hP0 (fun i ↦ ?_) hPη)
  -- the subfield generated by `Q` and `E` lies in `Q(θ)`
  refine Subfield.closure_le.2 ?_ (hc i)
  rintro y (⟨q, rfl⟩ | ⟨e, rfl⟩)
  · rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact Subfield.subset_closure (Or.inl ⟨q, rfl⟩)
  · exact pb.lift_mem_adjoin_simple _ _ e

end compositum

/-- A multivariate polynomial whose coefficients lie in the range of a ring homomorphism is the
image of a polynomial. -/
lemma exists_lift' {L₁ L₂ τ : Type*} [CommSemiring L₁] [CommSemiring L₂] (f : L₁ →+* L₂)
    (A' : MvPolynomial τ L₂) (h : ∀ m, A'.coeff m ∈ Set.range f) :
    ∃ A : MvPolynomial τ L₁, MvPolynomial.map f A = A' := by
  choose g hg using h
  refine ⟨∑ m ∈ A'.support, MvPolynomial.monomial m (g m), ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, hg]
  exact MvPolynomial.support_sum_monomial_coeff A'

section application

open IntermediateField

/-- A polynomial over `Ω[x']` all of whose coefficients have their coefficients in an intermediate
field `K` comes from a polynomial over `K[x']`. -/
theorem lifts_map_of_coeff_mem {F Ω τ : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) (P : (MvPolynomial τ Ω)[X]) (hP : ∀ n m, (P.coeff n).coeff m ∈ K) :
    P ∈ lifts (MvPolynomial.map (σ := τ) (algebraMap K Ω)) :=
  (lifts_iff_coeff_lifts P).mpr fun n ↦ exists_lift' _ _ fun m ↦ ⟨⟨_, hP n m⟩, rfl⟩

/-- A polynomial over `Ω[x']` comes from a polynomial over `K[x']` as soon as the coefficients of
all its coefficients lie in the intermediate field `K`. -/
theorem lifts_map_of_coeffs_subset {F Ω τ : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [DecidableEq Ω] (K : IntermediateField F Ω) (P : (MvPolynomial τ Ω)[X])
    (hP : ((P.support.biUnion fun i ↦ (P.coeff i).coeffs : Finset Ω) : Set Ω) ⊆ K) :
    P ∈ lifts (MvPolynomial.map (σ := τ) (algebraMap K Ω)) := by
  refine lifts_map_of_coeff_mem K P fun n m ↦ ?_
  by_cases h0 : (P.coeff n).coeff m = 0
  · rw [h0]; exact zero_mem _
  have hn : n ∈ P.support :=
    mem_support_iff.mpr fun hn0 ↦ h0 (by rw [hn0, MvPolynomial.coeff_zero])
  exact hP (Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨n, hn, MvPolynomial.coeff_mem_coeffs m h0⟩))

/-- A monic polynomial over `Ω[x']` whose coefficients have their coefficients in the intermediate
field `K` is the image of a monic polynomial over `K[x']` of the same degree. -/
theorem exists_monic_lift_of_coeffs_subset {F Ω τ : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [DecidableEq Ω] (K : IntermediateField F Ω) {P : (MvPolynomial τ Ω)[X]} (hm : P.Monic)
    (hP : ((P.support.biUnion fun i ↦ (P.coeff i).coeffs : Finset Ω) : Set Ω) ⊆ K) :
    ∃ P₀ : (MvPolynomial τ K)[X], P₀.map (MvPolynomial.map (algebraMap K Ω)) = P ∧ P₀.Monic ∧
      P₀.natDegree = P.natDegree := by
  have hinj : Function.Injective (MvPolynomial.map (σ := τ) (algebraMap K Ω)) :=
    MvPolynomial.map_injective _ (algebraMap K Ω).injective
  obtain ⟨P₀, rfl⟩ := (mem_lifts P).mp (lifts_map_of_coeffs_subset K P hP)
  exact ⟨P₀, rfl, monic_of_injective hinj hm, (natDegree_map_eq_of_injective hinj _).symm⟩

/-- Mapping a polynomial over `k[x']` to `K[x']` and then to `Ω[x']`, for an intermediate field
`K` of `Ω / k`, is mapping it to `Ω[x']`. -/
theorem map_map_algebraMap_intermediateField {Ω τ : Type*} [Field Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (G : (MvPolynomial τ k)[X]) :
    (G.map (MvPolynomial.map (algebraMap k K))).map (MvPolynomial.map (algebraMap K Ω)) =
      G.map (MvPolynomial.map (algebraMap k Ω)) := by
  rw [Polynomial.map_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  rw [RingHom.comp_apply, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- **Descent to a finite extension.** A factorization into monic polynomials of `G` over `Ω[x']`,
for `Ω / k` algebraic, is already defined over `E[x']` for a finite extension `E ⊆ Ω` of `k`
(the one generated by the finitely many coefficients). -/
theorem exists_finiteDimensional_monic_factors {τ Ω : Type*} [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (G : (MvPolynomial τ k)[X]) {A B : (MvPolynomial τ Ω)[X]}
    (hA : A.Monic) (hB : B.Monic) (hAB : A * B = G.map (MvPolynomial.map (algebraMap k Ω))) :
    ∃ E : IntermediateField k Ω, FiniteDimensional k E ∧ ∃ A₀ B₀ : (MvPolynomial τ E)[X],
      A₀.Monic ∧ B₀.Monic ∧ A₀.natDegree = A.natDegree ∧ B₀.natDegree = B.natDegree ∧
      A₀ * B₀ = G.map (MvPolynomial.map (algebraMap k E)) := by
  classical
  let S : Finset Ω := (A.support.biUnion fun i ↦ (A.coeff i).coeffs) ∪
    (B.support.biUnion fun i ↦ (B.coeff i).coeffs)
  obtain ⟨A₀, hA₀, hmA, hdA⟩ := exists_monic_lift_of_coeffs_subset (adjoin k (S : Set Ω)) hA
    ((Finset.coe_subset.2 Finset.subset_union_left).trans (subset_adjoin k _))
  obtain ⟨B₀, hB₀, hmB, hdB⟩ := exists_monic_lift_of_coeffs_subset (adjoin k (S : Set Ω)) hB
    ((Finset.coe_subset.2 Finset.subset_union_right).trans (subset_adjoin k _))
  refine ⟨adjoin k (S : Set Ω), finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, A₀, B₀, hmA, hmB, hdA, hdB,
    map_injective _ (MvPolynomial.map_injective _ (algebraMap _ Ω).injective) ?_⟩
  rw [Polynomial.map_mul, hA₀, hB₀, hAB, map_map_algebraMap_intermediateField]

/- ### Evaluating factorizations in a field -/

/-- Evaluation at `X i ↦ φ (X i)` with coefficients sent by `g` undoes `MvPolynomial.map f` when
`g ∘ f` agrees with `φ` on constants: then `eval₂Hom g (φ ∘ X) ∘ map f = φ`. -/
theorem _root_.MvPolynomial.eval₂Hom_comp_map_of_comp_eq {R S T σ : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring T] (f : R →+* S) (g : S →+* T) (φ : MvPolynomial σ R →+* T)
    (h : g.comp f = φ.comp MvPolynomial.C) :
    (MvPolynomial.eval₂Hom g fun i ↦ φ (MvPolynomial.X i)).comp (MvPolynomial.map f) = φ := by
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
  · simpa using congr($h c)
  · simp

/-- If `A * B` is the image of `G` under `f` and `G` mapped by `ψ ∘ f` vanishes at `z` in a domain,
then the image of `A` or of `B` under `ψ` vanishes at `z`. -/
theorem _root_.Polynomial.eval_map_eq_zero_or_of_mul_eq_map {R S T : Type*} [CommSemiring R]
    [CommSemiring S] [CommRing T] [IsDomain T] {f : R →+* S} {ψ : S →+* T} {A B : S[X]}
    {G : R[X]} (h : A * B = G.map f) {z : T} (hz : (G.map (ψ.comp f)).eval z = 0) :
    (A.map ψ).eval z = 0 ∨ (B.map ψ).eval z = 0 := by
  rwa [← mul_eq_zero, ← eval_mul, ← Polynomial.map_mul, h, Polynomial.map_map]

/-- The coefficients of the image of a polynomial over `E[x']` under evaluation
`eval₂Hom fE x` lie in the subfield generated by `s` and the image of `fE`, provided all `x i`
lie in `s`. -/
theorem _root_.Polynomial.coeff_map_eval₂Hom_mem_closure {σ E K : Type*} [CommSemiring E]
    [Field K] (fE : E →+* K) {x : σ → K} {s : Set K} (hx : ∀ i, x i ∈ s)
    (C : (MvPolynomial σ E)[X]) (n : ℕ) :
    (C.map (MvPolynomial.eval₂Hom fE x)).coeff n ∈ Subfield.closure (s ∪ Set.range fE) := by
  rw [coeff_map, MvPolynomial.coe_eval₂Hom]
  exact MvPolynomial.eval₂_mem (s := Subfield.closure (s ∪ Set.range fE))
    (fun _ _ ↦ Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
    fun i ↦ Subfield.subset_closure (Or.inl (hx i))

variable {τ Q N Ω : Type*} [CharZero k] [Field Q] [Field N] [Field Ω]
  [Algebra (MvPolynomial τ k) Q] [Algebra k Q] [IsScalarTower k (MvPolynomial τ k) Q]
  [Algebra Q N] [Algebra k N] [IsScalarTower k Q N] [FiniteDimensional Q N]
  [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

/-- **A factor with root `η`.** Let `G`, `Q` and `N = Q(η)` be as in
`irreducible_map_of_algClosedIn_functionField`, and let `G = A₀ B₀` be a factorization into monic
polynomials over `E[x']` for a finite extension `E` of `k`. Then one of the factors has degree at
least `deg G`: in the compositum of `N` and `E` (`exists_compositum`), `η` is a root of the image of
one factor, whose coefficients lie in the field generated by `Q` and `E`. -/
theorem le_natDegree_or_le_natDegree_of_mul_eq_map {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] (G : (MvPolynomial τ k)[X]) (η : N) (hη : Q⟮η⟯ = ⊤)
    (hroot : (G.map (algebraMap (MvPolynomial τ k) Q)).eval₂ (algebraMap Q N) η = 0)
    (hdeg : Module.finrank Q N = G.natDegree)
    (hk : ∀ w : N, IsAlgebraic k w → w ∈ (algebraMap k N).range)
    {A₀ B₀ : (MvPolynomial τ E)[X]} (hA₀ : A₀.Monic) (hB₀ : B₀.Monic)
    (hprod : A₀ * B₀ = G.map (MvPolynomial.map (algebraMap k E))) :
    G.natDegree ≤ A₀.natDegree ∨ G.natDegree ≤ B₀.natDegree := by
  obtain ⟨N', _, fM, fE, hcompat, hbound⟩ := exists_compositum (E := E) hk η hη
  set φ := (fM.comp (algebraMap Q N)).comp (algebraMap (MvPolynomial τ k) Q) with hφ
  set ψ : MvPolynomial τ E →+* N' := MvPolynomial.eval₂Hom fE fun i ↦ φ (MvPolynomial.X i)
  have hψ : ψ.comp (MvPolynomial.map (algebraMap k E)) = φ :=
    MvPolynomial.eval₂Hom_comp_map_of_comp_eq _ _ _ <| RingHom.ext fun c ↦ by
      simp only [hφ, RingHom.comp_apply, ← hcompat, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k (MvPolynomial τ k) Q, ← IsScalarTower.algebraMap_apply]
  have hz : (G.map (ψ.comp (MvPolynomial.map (algebraMap k E)))).eval (fM η) = 0 := by
    rw [hψ, hφ, ← Polynomial.map_map, ← Polynomial.map_map, eval_map, eval₂_map, ← hom_eval₂,
      hroot, map_zero]
  -- a factor with root `η` has degree at least `deg G`
  have key : ∀ C₀ : (MvPolynomial τ E)[X], C₀.Monic → (C₀.map ψ).eval (fM η) = 0 →
      G.natDegree ≤ C₀.natDegree := fun C₀ hC hCη ↦ by
    rw [← hdeg, ← hC.natDegree_map ψ]
    exact hbound _ (hC.map ψ).ne_zero
      (Polynomial.coeff_map_eval₂Hom_mem_closure fE (by exact fun _ ↦ ⟨_, rfl⟩) C₀) hCη
  exact (Polynomial.eval_map_eq_zero_or_of_mul_eq_map hprod hz).imp (key A₀ hA₀) (key B₀ hB₀)

/-- **Absolute irreducibility.** Let `G` be a monic polynomial over `k[x']`, let `Q` be a field
containing `k[x']` and `N = Q(η)` a field of degree `deg G` over `Q` in which `η` is a root of `G`.
If `k` is algebraically closed in `N`, then `G` is irreducible over every algebraic extension `Ω`
of `k` (as a polynomial over `Ω[x']`).

A monic factorization over `Ω[x']` descends to a finite extension `E` of `k`
(`exists_finiteDimensional_monic_factors`); mapping it into the compositum of `N` and `E`
(`exists_compositum`) makes `η` a root of one factor, whose degree is then at least `deg G`
(`le_natDegree_or_le_natDegree_of_mul_eq_map`). -/
theorem irreducible_map_of_algClosedIn_functionField
    (G : (MvPolynomial τ k)[X]) (hGm : G.Monic) (η : N) (hη : Q⟮η⟯ = ⊤)
    (hroot : (G.map (algebraMap (MvPolynomial τ k) Q)).eval₂ (algebraMap Q N) η = 0)
    (hdeg : Module.finrank Q N = G.natDegree)
    (hk : ∀ w : N, IsAlgebraic k w → w ∈ (algebraMap k N).range) :
    Irreducible (G.map (MvPolynomial.map (algebraMap k Ω))) := by
  have hd0 : 0 < G.natDegree := hdeg ▸ Module.finrank_pos
  rw [(hGm.map _).irreducible_iff_natDegree]
  refine ⟨fun h1 ↦ ?_, fun A B hA hB hAB ↦ ?_⟩
  · have h2 := hGm.natDegree_map (MvPolynomial.map (algebraMap k Ω))
    rw [h1, natDegree_one] at h2
    omega
  have hsum : A.natDegree + B.natDegree = G.natDegree := by
    rw [← hA.natDegree_mul hB, hAB, hGm.natDegree_map]
  obtain ⟨E, _, A₀, B₀, hA₀m, hB₀m, hA₀d, hB₀d, hprod⟩ :=
    exists_finiteDimensional_monic_factors G hA hB hAB
  rcases le_natDegree_or_le_natDegree_of_mul_eq_map G η hη hroot hdeg hk hA₀m hB₀m hprod with h | h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

end application

end Bertini
