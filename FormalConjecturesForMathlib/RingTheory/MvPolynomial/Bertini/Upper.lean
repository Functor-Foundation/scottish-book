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

public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Chart
public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Monic
/-!
# Bertini-type theorem, step 6: linear substitutions and the step from n+1 to n

An algebra homomorphism between polynomial rings is *linear* (`IsLinearHom`) if it sends every
variable to a linear form. Linear homomorphisms are closed under composition, and renamings and
shears are linear. The main result of this file is `exists_linear_step`: an irreducible polynomial
in the variables `y, x', x₂, x₃, x₁` has an irreducible image under a linear homomorphism to the
polynomial ring in `y, x', x₂, x₃` (restriction to a linear hyperplane after a linear change of
coordinates). After a shear makes the leading coefficient in `y` a non-zero constant
(`exists_shear_leadingCoeff`), the hyperplane is provided by
`exists_irreducible_hyperplane_of_leadingCoeff_eq_C`, which normalizes the polynomial to a monic
one with `Polynomial.irreducible_C_mul_iff_of_isUnit` (multiplying by a constant unit does not
change irreducibility).
-/

@[expose] public section

/-- Multiplying a polynomial by a constant unit does not change its irreducibility. -/
theorem Polynomial.irreducible_C_mul_iff_of_isUnit {R : Type*} [CommSemiring R] {u : R}
    (hu : IsUnit u) {p : Polynomial R} : Irreducible (Polynomial.C u * p) ↔ Irreducible p :=
  irreducible_isUnit_mul (Polynomial.isUnit_C.2 hu)

namespace Bertini

open MvPolynomial

variable {K : Type*} [Field K]

/-- An algebra homomorphism between polynomial rings is linear if it sends each variable to a
linear form. -/
def IsLinearHom {ι ι' : Type*} (φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι' K) : Prop :=
  ∀ j, φ (X j) ∈ Submodule.span K (Set.range (X : ι' → MvPolynomial ι' K))

theorem IsLinearHom.comp {ι ι' ι'' : Type*} {ψ : MvPolynomial ι' K →ₐ[K] MvPolynomial ι'' K}
    {φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι' K} (hψ : IsLinearHom ψ) (hφ : IsLinearHom φ) :
    IsLinearHom (ψ.comp φ) := by
  intro j
  have hmap : ∀ x ∈ Submodule.span K (Set.range (X : ι' → MvPolynomial ι' K)),
      ψ x ∈ Submodule.span K (Set.range (X : ι'' → MvPolynomial ι'' K)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hψ i
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  exact hmap _ (hφ j)

theorem isLinearHom_rename {ι ι' : Type*} (e : ι → ι') :
    IsLinearHom (rename e : MvPolynomial ι K →ₐ[K] MvPolynomial ι' K) := fun j ↦ by
  rw [rename_X]
  exact Submodule.subset_span ⟨e j, rfl⟩

theorem isLinearHom_shear {ι₀ : Type*} (v : Option ι₀ → K) : IsLinearHom (shear v) := by
  intro j
  cases j with
  | none =>
    simp only [shear, aeval_X, Option.elim_none]
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
  | some i =>
    simp only [shear, aeval_X, Option.elim_some]
    rw [← smul_eq_C_mul]
    exact add_mem (Submodule.subset_span ⟨some i, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))

section hyper

variable {κ : Type*} (a₀ : κ)

/-- Restriction to the linear hyperplane `x₁ = t₀ x₂ - c x₃`, in all variables including `y`. -/
noncomputable def hyperAlgHom (c t₀ : K) :
    MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) K →ₐ[K] MvPolynomial (Option (κ ⊕ Unit)) K :=
  aeval fun j ↦ Option.elim j (X none)
    (Sum.elim (fun i ↦ X (some i))
      fun _ ↦ C t₀ * X (some (Sum.inl a₀)) - C c * X (some (Sum.inr ())))

/-- `hyperAlgHom` is `hyperHom` applied to the coefficients of a polynomial in `y`. -/
theorem optionEquivLeft_hyperAlgHom (c t₀ : K)
    (p : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) K) :
    optionEquivLeft K (κ ⊕ Unit) (hyperAlgHom a₀ c t₀ p) =
      (optionEquivLeft K ((κ ⊕ Unit) ⊕ Unit) p).map (hyperHom a₀ c t₀) := by
  have key : ((optionEquivLeft K (κ ⊕ Unit)).toAlgHom.toRingHom).comp
      (hyperAlgHom a₀ c t₀).toRingHom =
      (Polynomial.mapRingHom (hyperHom a₀ c t₀)).comp
        (optionEquivLeft K ((κ ⊕ Unit) ⊕ Unit)).toAlgHom.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp [hyperAlgHom, hyperHom]
    · rcases j with _ | ((i | u) | u) <;> simp [hyperAlgHom, hyperHom]
  exact RingHom.congr_fun key p

theorem isLinearHom_hyperAlgHom (c t₀ : K) : IsLinearHom (hyperAlgHom (K := K) a₀ c t₀) := by
  intro j
  rcases j with _ | (i | u)
  · simp only [hyperAlgHom, aeval_X, Option.elim_none]
    exact Submodule.subset_span ⟨none, rfl⟩
  · simp only [hyperAlgHom, aeval_X, Option.elim_some, Sum.elim_inl]
    exact Submodule.subset_span ⟨some i, rfl⟩
  · simp only [hyperAlgHom, aeval_X, Option.elim_some, Sum.elim_inr]
    rw [← smul_eq_C_mul, ← smul_eq_C_mul]
    exact sub_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (Sum.inl a₀), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (Sum.inr ()), rfl⟩))

/-- An irreducible polynomial in `y` over `MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K` whose leading
coefficient is a non-zero constant stays irreducible after the restriction `hyperHom` to some
hyperplane `x₁ = t₀ x₂ - c x₃`, over an algebraically closed field of characteristic zero. -/
theorem exists_irreducible_hyperplane_of_leadingCoeff_eq_C [IsAlgClosed K] [CharZero K]
    [Finite κ] {F : Polynomial (MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K)} (hF : Irreducible F)
    {a : K} (ha : a ≠ 0) (hlead : F.leadingCoeff = C a) :
    ∃ c t₀ : K, Irreducible (F.map (hyperHom a₀ c t₀)) := by
  have hu : IsUnit (C a⁻¹ : MvPolynomial ((κ ⊕ Unit) ⊕ Unit) K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map C
  have hm : (Polynomial.C (C a⁻¹) * F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlead, ← C_mul,
      inv_mul_cancel₀ ha, C_1]
  obtain ⟨c, -, t₀, -, hirr⟩ := exists_irreducible_hyperplane a₀ _ hm
    ((Polynomial.irreducible_C_mul_iff_of_isUnit hu).2 hF) Set.univ Set.univ Set.infinite_univ
    Set.infinite_univ
  refine ⟨c, t₀, (Polynomial.irreducible_C_mul_iff_of_isUnit (hu.map (hyperHom a₀ c t₀))).1 ?_⟩
  rwa [Polynomial.map_mul, Polynomial.map_C] at hirr

end hyper

/-- **The step from `n + 1` to `n` variables.** Let `K` be algebraically closed of characteristic
zero. An irreducible polynomial in the variables indexed by `Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)`
(that is, in `N + 4` variables) has an irreducible image under a linear homomorphism to the
polynomial ring in the variables indexed by `Option (Fin (N + 1) ⊕ Unit)` (`N + 3` variables). -/
theorem exists_linear_step [IsAlgClosed K] [CharZero K] (N : ℕ)
    (f : MvPolynomial (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) K) (hf : Irreducible f) :
    ∃ φ : MvPolynomial (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) K →ₐ[K] MvPolynomial (Option (Fin (N + 1) ⊕ Unit)) K,
      IsLinearHom φ ∧ Irreducible (φ f) := by
  obtain ⟨v, hv0, a, ha, hlead⟩ := exists_shear_leadingCoeff f hf.ne_zero
  have hF : Irreducible (optionEquivLeft K ((Fin (N + 1) ⊕ Unit) ⊕ Unit) (shear v f)) :=
    (MulEquiv.irreducible_iff (optionEquivLeft K _)).mpr
      ((MulEquiv.irreducible_iff (shearEquiv hv0)).mpr hf)
  obtain ⟨c, t₀, hirr⟩ := exists_irreducible_hyperplane_of_leadingCoeff_eq_C 0 hF ha hlead
  refine ⟨(hyperAlgHom (0 : Fin (N + 1)) c t₀).comp (shear v),
    (isLinearHom_hyperAlgHom _ c t₀).comp (isLinearHom_shear v), ?_⟩
  rw [AlgHom.comp_apply, ← MulEquiv.irreducible_iff (optionEquivLeft K (Fin (N + 1) ⊕ Unit)),
    optionEquivLeft_hyperAlgHom]
  exact hirr

/-- **Reduction to three variables.** Over an algebraically closed field of characteristic zero,
an irreducible polynomial in `N + 3` variables has an irreducible image under a linear
homomorphism to the polynomial ring in three variables. -/
theorem exists_linear_to_three [IsAlgClosed K] [CharZero K] :
    ∀ (N : ℕ) (ι : Type) [Finite ι], Nat.card ι = N + 3 →
      ∀ f : MvPolynomial ι K, Irreducible f →
        ∃ φ : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin 3) K,
          IsLinearHom φ ∧ Irreducible (φ f) := by
  intro N
  induction N with
  | zero =>
    intro ι _ hcard f hf
    let e : ι ≃ Fin 3 := Finite.equivFinOfCardEq hcard
    exact ⟨rename e, isLinearHom_rename e, (MulEquiv.irreducible_iff (renameEquiv K e)).mpr hf⟩
  | succ N ih =>
    intro ι _ hcard f hf
    have hc : Nat.card (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) = N + 1 + 3 := by
      rw [Nat.card_eq_fintype_card]
      simp
    let e : ι ≃ Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit) :=
      (Finite.equivFinOfCardEq hcard).trans (Finite.equivFinOfCardEq hc).symm
    have h1 : Irreducible (rename e f) := (MulEquiv.irreducible_iff (renameEquiv K e)).mpr hf
    obtain ⟨φ₁, hφ₁, hirr₁⟩ := exists_linear_step N (rename e f) h1
    have hc' : Nat.card (Option (Fin (N + 1) ⊕ Unit)) = N + 3 := by
      rw [Nat.card_eq_fintype_card]
      simp
    obtain ⟨φ₂, hφ₂, hirr₂⟩ := ih (Option (Fin (N + 1) ⊕ Unit)) hc' _ hirr₁
    exact ⟨φ₂.comp (φ₁.comp (rename e)), hφ₂.comp (hφ₁.comp (isLinearHom_rename e)), hirr₂⟩

/-- A linear homomorphism between polynomial rings in finitely many variables is a substitution
of linear forms given by a matrix. -/
theorem IsLinearHom.exists_matrix {n k : ℕ}
    {φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin k) K} (hφ : IsLinearHom φ) :
    ∃ P : Fin k → Fin n → K, ∀ f, φ f = aeval (fun j ↦ ∑ i, C (P i j) * X i) f := by
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hφ j)
  refine ⟨fun i j ↦ c j i, fun f ↦ ?_⟩
  conv_lhs => rw [aeval_unique φ]
  congr 2
  funext j
  rw [Function.comp_apply, ← hc j]
  exact Finset.sum_congr rfl fun i _ ↦ smul_eq_C_mul _ _

end Bertini
