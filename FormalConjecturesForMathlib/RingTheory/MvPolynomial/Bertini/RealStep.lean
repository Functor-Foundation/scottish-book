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

public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Real
public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Upper
public import Mathlib.Analysis.Complex.Polynomial.Basic
/-!
# Bertini-type theorem, real case: the step with real data

Step R2 of the Bertini argument. Shears and hyperplane restrictions with real parameters
commute with the base change `ℝ → ℂ` (`toC_shear`, `toC_hyperAlgHom`), hence they act on
`a + i b` through its real and imaginary parts (`cplx_shear`, `cplx_hyperAlgHom`). The two
points of the step come from `exists_points_of_indep`, via
`MvPolynomial.C_mul_X_sub_C_mul_X_ne_zero` (a nonzero linear form in two variables) and
`MvPolynomial.eq_zero_of_eval_ne_zero_imp` (a polynomial vanishing off the zero set of a nonzero
polynomial is zero). After a shear the leading coefficient in `x₀` is normalised with
`isUnit_C_C_inv` and `monic_C_C_inv_mul`; irreducibility passes through the normalisation and the
restriction by `irreducible_C_C_inv_mul_optionEquivLeft` and
`irreducible_hyperAlgHom_of_irreducible_map`.
The real parameters of the step are chosen with
`exists_real_lineHom_coeff_ne_zero` (a real shear direction), `finite_bad_indep_imp`
(independence survives the restriction for cofinitely many parameters) and
`exists_real_of_finite_bad` (real parameters avoiding two cofinite families of bad values).
The induction down to three variables (`exists_real_linear_to_three`) renames the variables along
an equivalence (`exists_real_linear_of_equiv`, via `irreducible_cplx_rename`) and chains
reductions with `exists_real_linear_comp`.
-/

@[expose] public section

namespace Bertini

open MvPolynomial

variable {ι₀ : Type*}

/-- A real shear commutes with the base change to `ℂ`. -/
theorem toC_shear (v : Option ι₀ → ℝ) (p : MvPolynomial (Option ι₀) ℝ) :
    toC (shear v p) = shear (fun j ↦ (v j : ℂ)) (toC p) := by
  have key : (toC (σ := Option ι₀)).comp (shear v).toRingHom =
      (shear (fun j ↦ (v j : ℂ))).toRingHom.comp toC := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp [shear]
    · cases j <;> simp [shear]
  exact RingHom.congr_fun key p

/-- A real shear acts on `a + i b` through `a` and `b`. -/
theorem cplx_shear (v : Option ι₀ → ℝ) (a b : MvPolynomial (Option ι₀) ℝ) :
    cplx (shear v a) (shear v b) = shear (fun j ↦ (v j : ℂ)) (cplx a b) := by
  rw [cplx, cplx, toC_shear, toC_shear, map_add, map_mul]
  congr 2
  simp [shear]

section hyper

variable {κ : Type*} (a₀ : κ)

/-- A hyperplane restriction with real parameters commutes with the base change to `ℂ`. -/
theorem toC_hyperAlgHom (c t₀ : ℝ) (p : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) ℝ) :
    toC (hyperAlgHom a₀ c t₀ p) = hyperAlgHom a₀ (c : ℂ) (t₀ : ℂ) (toC p) := by
  have key : (toC (σ := Option (κ ⊕ Unit))).comp (hyperAlgHom a₀ c t₀).toRingHom =
      (hyperAlgHom a₀ (c : ℂ) (t₀ : ℂ)).toRingHom.comp toC := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp [hyperAlgHom]
    · rcases j with _ | (i | u) <;> simp [hyperAlgHom]
  exact RingHom.congr_fun key p

/-- A hyperplane restriction with real parameters acts on `a + i b` through `a` and `b`. -/
theorem cplx_hyperAlgHom (c t₀ : ℝ) (a b : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) ℝ) :
    cplx (hyperAlgHom a₀ c t₀ a) (hyperAlgHom a₀ c t₀ b) =
      hyperAlgHom a₀ (c : ℂ) (t₀ : ℂ) (cplx a b) := by
  rw [cplx, cplx, toC_hyperAlgHom, toC_hyperAlgHom, map_add, map_mul]
  congr 2
  simp [hyperAlgHom]

end hyper

section points

variable {τ : Type*}

/- ### Auxiliary lemmas -/

/-- The linear form `y X i - x X j` in two distinct variables is nonzero unless `x = y = 0`. -/
theorem _root_.MvPolynomial.C_mul_X_sub_C_mul_X_ne_zero {R : Type*} [CommRing R]
    {i j : τ} (hij : i ≠ j) {x y : R} (hxy : x ≠ 0 ∨ y ≠ 0) :
    (C y * X i - C x * X j : MvPolynomial τ R) ≠ 0 := by
  classical
  intro h0
  rcases hxy with hx | hy
  · have := congrArg (eval (Pi.single j (1 : R))) h0
    simp [hij] at this
    exact hx this
  · have := congrArg (eval (Pi.single i (1 : R))) h0
    simp [hij.symm] at this
    exact hy this

/-- Over an infinite integral domain, a polynomial `f` vanishing at every point where a nonzero
polynomial `g` does not vanish is zero. -/
theorem _root_.MvPolynomial.eq_zero_of_eval_ne_zero_imp {R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] {f g : MvPolynomial τ R} (hg : g ≠ 0) (h : ∀ p, eval p g ≠ 0 → eval p f = 0) :
    f = 0 := by
  refine (mul_eq_zero.mp (MvPolynomial.funext fun p ↦ ?_)).resolve_right hg
  rw [map_mul, map_zero]
  by_cases hp : eval p g = 0
  · rw [hp, mul_zero]
  · rw [h p hp, zero_mul]

/- ### Two points -/

/-- **Two points.** If `a`, `b` are linearly independent real polynomials and `i₂ ≠ i₃` are two
variables, there are points `p`, `q` with `p₂ q₃ ≠ p₃ q₂` and `a(p) b(q) ≠ a(q) b(p)`. -/
theorem exists_points_of_indep {a b : MvPolynomial τ ℝ} (hind : IndepPair a b) {i₂ i₃ : τ}
    (hne : i₂ ≠ i₃) :
    ∃ p q : τ → ℝ, p i₂ * q i₃ - p i₃ * q i₂ ≠ 0 ∧
      eval p a * eval q b - eval q a * eval p b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  -- `a` vanishes at every point `q` with `q₂ ≠ 0`
  have hA : ∀ q : τ → ℝ, q i₂ ≠ 0 → eval q a = 0 := by
    intro q hq
    have h2 := eq_zero_of_eval_ne_zero_imp
      (C_mul_X_sub_C_mul_X_ne_zero hne (y := q i₃) (.inl hq))
      (f := C (eval q b) * a + C (-(eval q a)) * b)
      fun p hp ↦ ?_
    · exact neg_eq_zero.1 (hind _ _ h2).2
    simp only [map_mul, map_add, map_sub, eval_C, eval_X] at hp ⊢
    have := hcon p q fun h ↦ hp (by linarith)
    linarith
  have ha0 : a = 0 := eq_zero_of_eval_ne_zero_imp (X_ne_zero i₂) fun q hq ↦ hA q (by simpa using hq)
  exact one_ne_zero (hind 1 0 (by rw [ha0, mul_zero, C_0, zero_mul, add_zero])).1

end points

/-- A nonzero polynomial `E(c, t)` (a polynomial in `t` with coefficients polynomials in `c`)
vanishes, for all but finitely many `c`, at only finitely many `t`. -/
theorem finite_bad_of_ne_zero {E : Polynomial (Polynomial ℝ)} (hE : E ≠ 0) :
    {c : ℝ | ¬ {t : ℝ | (E.map (Polynomial.evalRingHom c)).eval t = 0}.Finite}.Finite := by
  obtain ⟨k, hk⟩ : ∃ k, E.coeff k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hE (Polynomial.ext (by simpa using hcon))
  refine (Multiset.finite_toSet (E.coeff k).roots).subset fun c hc ↦ ?_
  refine (Polynomial.mem_roots hk).mpr ?_
  by_contra hroot
  have hne : E.map (Polynomial.evalRingHom c) ≠ 0 := by
    intro h0
    have := congrArg (fun P : Polynomial ℝ ↦ P.coeff k) h0
    simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at this
    exact hroot this
  exact hc ((Multiset.finite_toSet (E.map (Polynomial.evalRingHom c)).roots).subset
    fun t ht ↦ (Polynomial.mem_roots hne).mpr ht)

/-- **Cramer's rule for a pencil of planes.** If `x₂ y₃ ≠ x₃ y₂`, the two points `x`, `y` lie on a
common plane `z₁ = t z₂ - c z₃`. -/
theorem exists_eq_mul_sub_mul {K : Type*} [Field K] {x₁ x₂ x₃ y₁ y₂ y₃ : K}
    (h : x₂ * y₃ - x₃ * y₂ ≠ 0) :
    ∃ c t : K, x₁ = t * x₂ - c * x₃ ∧ y₁ = t * y₂ - c * y₃ := by
  refine ⟨(y₂ * x₁ - x₂ * y₁) / (x₂ * y₃ - x₃ * y₂), (x₁ * y₃ - x₃ * y₁) / (x₂ * y₃ - x₃ * y₂),
    ?_, ?_⟩ <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff h]
    ring

/-- Two real polynomials whose values at two points form a nonsingular `2 × 2` matrix are
linearly independent. -/
theorem IndepPair.of_eval_mul_sub_ne_zero {σ : Type*} {a b : MvPolynomial σ ℝ} {x y : σ → ℝ}
    (h : eval x a * eval y b - eval y a * eval x b ≠ 0) : IndepPair a b := by
  intro α β hrel
  have e1 := congrArg (eval x) hrel
  have e2 := congrArg (eval y) hrel
  simp only [map_add, map_mul, eval_C, map_zero] at e1 e2
  constructor
  · have : α * (eval x a * eval y b - eval y a * eval x b) = 0 := by
      linear_combination eval y b * e1 - eval x b * e2
    exact (mul_eq_zero.mp this).resolve_right h
  · have : β * (eval x a * eval y b - eval y a * eval x b) = 0 := by
      linear_combination eval x a * e2 - eval y a * e1
    exact (mul_eq_zero.mp this).resolve_right h

section indep

variable {κ : Type*} (a₀ : κ)

/-- The point of the ambient space lying over the point `u` of the hyperplane
`x₁ = t x₂ - c x₃`. -/
def liftPt (c t : ℝ) (u : Option (κ ⊕ Unit) → ℝ) : Option ((κ ⊕ Unit) ⊕ Unit) → ℝ :=
  fun j ↦ Option.elim j (u none)
    (Sum.elim (fun i ↦ u (some i)) fun _ ↦ t * u (some (Sum.inl a₀)) - c * u (some (Sum.inr ())))

/-- The point of the hyperplane `x₁ = t x₂ - c x₃` below a point `p` of the ambient space: forget
the coordinate `x₁`. -/
def restrictPt (p : Option ((κ ⊕ Unit) ⊕ Unit) → ℝ) : Option (κ ⊕ Unit) → ℝ :=
  fun j ↦ Option.elim j (p none) fun i ↦ p (some (Sum.inl i))

/-- A point of the hyperplane `x₁ = t x₂ - c x₃` is the lift of its restriction. -/
theorem liftPt_restrictPt {c t : ℝ} {p : Option ((κ ⊕ Unit) ⊕ Unit) → ℝ}
    (h : p (some (Sum.inr ())) =
      t * p (some (Sum.inl (Sum.inl a₀))) - c * p (some (Sum.inl (Sum.inr ())))) :
    liftPt a₀ c t (restrictPt p) = p := by
  funext j
  rcases j with _ | (i | u)
  · rfl
  · rfl
  · exact h.symm

/-- Evaluating the hyperplane restriction at `u` is evaluating at the lifted point. -/
theorem eval_hyperAlgHom (c t : ℝ) (u : Option (κ ⊕ Unit) → ℝ)
    (p : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) ℝ) :
    eval u (hyperAlgHom a₀ c t p) = eval (liftPt a₀ c t u) p := by
  have key : (eval u).comp (hyperAlgHom a₀ c t).toRingHom = eval (liftPt a₀ c t u) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp [hyperAlgHom]
    · rcases j with _ | (i | u') <;> simp [hyperAlgHom, liftPt]
  exact RingHom.congr_fun key p

/-- The lifted point with the parameters `c` (inner variable) and `t` (outer variable) as
indeterminates. -/
noncomputable def polyPt (u : Option (κ ⊕ Unit) → ℝ) :
    Option ((κ ⊕ Unit) ⊕ Unit) → Polynomial (Polynomial ℝ) :=
  fun j ↦ Option.elim j (Polynomial.C (Polynomial.C (u none)))
    (Sum.elim (fun i ↦ Polynomial.C (Polynomial.C (u (some i))))
      fun _ ↦ Polynomial.X * Polynomial.C (Polynomial.C (u (some (Sum.inl a₀)))) -
        Polynomial.C Polynomial.X * Polynomial.C (Polynomial.C (u (some (Sum.inr ())))))

theorem eval_map_aeval_polyPt (c t : ℝ) (u : Option (κ ⊕ Unit) → ℝ)
    (p : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) ℝ) :
    ((aeval (polyPt a₀ u) p).map (Polynomial.evalRingHom c)).eval t =
      eval (liftPt a₀ c t u) p := by
  have key : (Polynomial.evalRingHom t).comp ((Polynomial.mapRingHom
      (Polynomial.evalRingHom c)).comp (aeval (polyPt a₀ u)).toRingHom) =
      eval (liftPt a₀ c t u) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · simp
    · rcases j with _ | (i | u')
      · simp [polyPt, liftPt]
      · simp [polyPt, liftPt]
      · simp [polyPt, liftPt]
        ring
  exact RingHom.congr_fun key p

/-- **Independence survives the hyperplane restriction.** If `a`, `b` are linearly independent
over `ℝ`, then for all but finitely many `c`, the restrictions of `a` and `b` to the hyperplane
`x₁ = t x₂ - c x₃` are linearly independent for all but finitely many `t`. -/
theorem finite_bad_indep {a b : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) ℝ}
    (hind : IndepPair a b) :
    {c : ℝ | ¬ {t : ℝ | ¬ IndepPair (hyperAlgHom a₀ c t a)
      (hyperAlgHom a₀ c t b)}.Finite}.Finite := by
  obtain ⟨p, q, hδ, hD⟩ := exists_points_of_indep hind
    (i₂ := some (Sum.inl (Sum.inl a₀))) (i₃ := some (Sum.inl (Sum.inr ()))) (by simp)
  obtain ⟨cs, ts, hp, hq⟩ :=
    exists_eq_mul_sub_mul (x₁ := p (some (Sum.inr ()))) (y₁ := q (some (Sum.inr ()))) hδ
  set u := restrictPt p
  set w := restrictPt q
  set E : Polynomial (Polynomial ℝ) := aeval (polyPt a₀ u) a * aeval (polyPt a₀ w) b -
    aeval (polyPt a₀ w) a * aeval (polyPt a₀ u) b with hEdef
  have hEval : ∀ c t : ℝ, (E.map (Polynomial.evalRingHom c)).eval t =
      eval (liftPt a₀ c t u) a * eval (liftPt a₀ c t w) b -
        eval (liftPt a₀ c t w) a * eval (liftPt a₀ c t u) b := fun c t ↦ by
    rw [hEdef, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_mul, eval_map_aeval_polyPt, eval_map_aeval_polyPt,
      eval_map_aeval_polyPt, eval_map_aeval_polyPt]
  have hE : E ≠ 0 := fun h0 ↦ hD <| by
    have := hEval cs ts
    rwa [h0, Polynomial.map_zero, Polynomial.eval_zero, liftPt_restrictPt a₀ hp,
      liftPt_restrictPt a₀ hq, eq_comm] at this
  refine (finite_bad_of_ne_zero hE).subset fun c hc hfin ↦ hc (hfin.subset fun t ht ↦ ?_)
  by_contra hne
  refine ht (IndepPair.of_eval_mul_sub_ne_zero (x := u) (y := w) ?_)
  rwa [eval_hyperAlgHom, eval_hyperAlgHom, eval_hyperAlgHom, eval_hyperAlgHom, ← hEval]

/-- **Conditional independence survives the hyperplane restriction.** For all but finitely many
`c`, for all but finitely many `t`, if `a`, `b` are linearly independent over `ℝ` then so are their
restrictions to the hyperplane `x₁ = t x₂ - c x₃`. -/
theorem finite_bad_indep_imp (a b : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) ℝ) :
    {c : ℝ | ¬ {t : ℝ | ¬ (IndepPair a b → IndepPair (hyperAlgHom a₀ c t a)
      (hyperAlgHom a₀ c t b))}.Finite}.Finite := by
  by_cases hind : IndepPair a b
  · simpa [hind] using finite_bad_indep a₀ hind
  · simp [hind]

end indep

/-- Linear independence is preserved by injective algebra homomorphisms. -/
theorem IndepPair.map {σ τ : Type*} {a b : MvPolynomial σ ℝ} (h : IndepPair a b)
    (φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial τ ℝ) (hφ : Function.Injective φ) :
    IndepPair (φ a) (φ b) := by
  intro α β hrel
  apply h
  apply hφ
  rw [map_add, map_mul, map_mul, algHom_C, algHom_C, map_zero]
  exact hrel

/- ### Normalising the leading coefficient -/

section normalise

variable {K : Type*} [Field K]

/-- Over a field, the constant `C (C z⁻¹)` of `(MvPolynomial σ K)[X]` is a unit when `z ≠ 0`. -/
theorem isUnit_C_C_inv {σ : Type*} {z : K} (hz : z ≠ 0) :
    IsUnit (Polynomial.C (C z⁻¹ : MvPolynomial σ K)) :=
  Polynomial.isUnit_C.mpr ((isUnit_iff_ne_zero.mpr (inv_ne_zero hz)).map C)

/-- A polynomial over `MvPolynomial σ K` whose leading coefficient is the nonzero constant `C z`
becomes monic after multiplication by `C (C z⁻¹)`. -/
theorem monic_C_C_inv_mul {σ : Type*} {f : Polynomial (MvPolynomial σ K)} {z : K} (hz : z ≠ 0)
    (h : f.leadingCoeff = C z) : (Polynomial.C (C z⁻¹) * f).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h, ← C_mul,
    inv_mul_cancel₀ hz, C_1]

/-- An irreducible polynomial in the variables `Option σ`, viewed as a polynomial in `x₀` and
multiplied by the unit `C (C z⁻¹)`, stays irreducible. -/
theorem irreducible_C_C_inv_mul_optionEquivLeft {σ : Type*} {p : MvPolynomial (Option σ) K}
    (hp : Irreducible p) {z : K} (hz : z ≠ 0) :
    Irreducible (Polynomial.C (C z⁻¹) * optionEquivLeft K σ p) :=
  (irreducible_isUnit_mul (isUnit_C_C_inv hz)).mpr
    ((MulEquiv.irreducible_iff (optionEquivLeft K σ)).mpr hp)

/-- If the restriction of the coefficients of `C (C z⁻¹) p` (viewed as a polynomial in `x₀`) to
the hyperplane `x₁ = t₀ x₂ - c x₃` is irreducible, then so is the restriction of `p`. -/
theorem irreducible_hyperAlgHom_of_irreducible_map {κ : Type*} (a₀ : κ) {c t₀ z : K}
    (hz : z ≠ 0) {p : MvPolynomial (Option ((κ ⊕ Unit) ⊕ Unit)) K}
    (h : Irreducible ((Polynomial.C (C z⁻¹) *
      optionEquivLeft K ((κ ⊕ Unit) ⊕ Unit) p).map (hyperHom a₀ c t₀))) :
    Irreducible (hyperAlgHom a₀ c t₀ p) := by
  have hC : hyperHom a₀ c t₀ (C z⁻¹) = C z⁻¹ := by simp [hyperHom]
  rw [Polynomial.map_mul, Polynomial.map_C, hC] at h
  rw [← MulEquiv.irreducible_iff (optionEquivLeft K (κ ⊕ Unit)), optionEquivLeft_hyperAlgHom]
  exact (irreducible_isUnit_mul (isUnit_C_C_inv hz)).mp h

end normalise

/-- **The hyperplane step after a given shear, cofinite form.** Let `G` be an irreducible complex
polynomial in `N + 4` variables and `v` a direction in which its top-degree part does not vanish,
with `v none ≠ 0`. Then for all but finitely many `c`, the restriction of the sheared polynomial
to the hyperplane `x₁ = t₀ x₂ - c x₃` is irreducible for all but finitely many `t₀`. -/
theorem finite_bad_shear_hyperplane (N : ℕ)
    (G : MvPolynomial (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) ℂ) (hG : Irreducible G)
    (v : Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit) → ℂ) (hv0 : v none ≠ 0)
    (hv : (lineHom v G).coeff G.totalDegree ≠ 0) :
    {c : ℂ | ¬ {t₀ : ℂ | ¬ Irreducible
      (hyperAlgHom (0 : Fin (N + 1)) c t₀ (shear v G))}.Finite}.Finite := by
  obtain ⟨z, hz, hlead⟩ := shear_leadingCoeff v G hv
  have h2 : Irreducible (shear v G) := (MulEquiv.irreducible_iff (shearEquiv hv0)).mpr hG
  refine (finite_bad_hyperplane (0 : Fin (N + 1)) _ (monic_C_C_inv_mul hz hlead)
    (irreducible_C_C_inv_mul_optionEquivLeft h2 hz)).subset fun c hc hfin ↦
      hc (hfin.subset fun t₀ ht hirr ↦ ht ?_)
  exact irreducible_hyperAlgHom_of_irreducible_map _ hz hirr

/- ### Choosing real data -/

/-- A nonzero complex polynomial has a *real* direction `v` with `v j₀ ≠ 0` in which its top-degree
part does not vanish. -/
theorem exists_real_lineHom_coeff_ne_zero {σ : Type*} (f : MvPolynomial σ ℂ) (hf : f ≠ 0)
    (j₀ : σ) :
    ∃ v : σ → ℝ, v j₀ ≠ 0 ∧ (lineHom (fun j ↦ (v j : ℂ)) f).coeff f.totalDegree ≠ 0 := by
  obtain ⟨v', hvs, hv0', hv⟩ := exists_lineHom_coeff_ne_zero_of_infinite f hf j₀
    (Set.range ((↑) : ℝ → ℂ)) (Set.infinite_range_of_injective Complex.ofReal_injective)
  choose v hveq using hvs
  obtain rfl : v' = fun j ↦ (v j : ℂ) := funext fun j ↦ (hveq j).symm
  exact ⟨v, fun h0 ↦ hv0' (by simp [h0]), hv⟩

/-- **Real parameters off two cofinite families.** If for all but finitely many complex `c` the
property `P c t` holds for all but finitely many complex `t`, and likewise for a property `Q` of
real parameters, then `P` and `Q` hold simultaneously at some pair of real parameters. -/
theorem exists_real_of_finite_bad {P : ℂ → ℂ → Prop} {Q : ℝ → ℝ → Prop}
    (hP : {c : ℂ | ¬ {t : ℂ | ¬ P c t}.Finite}.Finite)
    (hQ : {c : ℝ | ¬ {t : ℝ | ¬ Q c t}.Finite}.Finite) :
    ∃ c t : ℝ, P c t ∧ Q c t := by
  obtain ⟨c, -, hc⟩ :=
    (Set.infinite_univ.sdiff ((hP.preimage Complex.ofReal_injective.injOn).union hQ)).nonempty
  have hc1 : {t : ℂ | ¬ P c t}.Finite := not_not.mp fun h ↦ hc (Or.inl h)
  have hc2 : {t : ℝ | ¬ Q c t}.Finite := not_not.mp fun h ↦ hc (Or.inr h)
  obtain ⟨t, -, ht⟩ :=
    (Set.infinite_univ.sdiff ((hc1.preimage Complex.ofReal_injective.injOn).union hc2)).nonempty
  exact ⟨c, t, not_not.mp fun h ↦ ht (Or.inl h), not_not.mp fun h ↦ ht (Or.inr h)⟩

/-- **The real step from `n + 1` to `n` variables.** Let `a`, `b` be real polynomials in `N + 4`
variables such that `a + i b` is irreducible over `ℂ`. Then there is a linear homomorphism `φ`
with real coefficients to the polynomial ring in `N + 3` variables such that `φ a + i φ b` is
irreducible over `ℂ`, and such that `φ a`, `φ b` are linearly independent if `a`, `b` are. -/
theorem exists_real_linear_step (N : ℕ)
    (a b : MvPolynomial (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) ℝ) (hG : Irreducible (cplx a b)) :
    ∃ φ : MvPolynomial (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) ℝ →ₐ[ℝ]
        MvPolynomial (Option (Fin (N + 1) ⊕ Unit)) ℝ,
      IsLinearHom φ ∧ Irreducible (cplx (φ a) (φ b)) ∧
        (IndepPair a b → IndepPair (φ a) (φ b)) := by
  obtain ⟨v, hv0, hv⟩ := exists_real_lineHom_coeff_ne_zero (cplx a b) hG.ne_zero none
  obtain ⟨c, t, hirr, hind⟩ := exists_real_of_finite_bad
    (finite_bad_shear_hyperplane N (cplx a b) hG (fun j ↦ (v j : ℂ))
      (Complex.ofReal_ne_zero.mpr hv0) hv)
    (finite_bad_indep_imp (0 : Fin (N + 1)) (shear v a) (shear v b))
  refine ⟨(hyperAlgHom (0 : Fin (N + 1)) c t).comp (shear v),
    (isLinearHom_hyperAlgHom _ c t).comp (isLinearHom_shear v), ?_, fun h ↦ ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, cplx_hyperAlgHom, cplx_shear]
    exact hirr
  · exact hind (h.map (shear v) (shearEquiv hv0).injective)

/-- Renaming the variables acts on `a + i b` through `a` and `b`. -/
theorem cplx_rename {σ τ : Type*} (e : σ → τ) (a b : MvPolynomial σ ℝ) :
    cplx (rename e a) (rename e b) = rename e (cplx a b) := by
  rw [cplx, cplx, toC, map_rename, map_rename, map_add, map_mul, rename_C]

/-- Renaming the variables along an equivalence preserves irreducibility of `a + i b`. -/
theorem irreducible_cplx_rename {σ τ : Type*} (e : σ ≃ τ) {a b : MvPolynomial σ ℝ}
    (hG : Irreducible (cplx a b)) : Irreducible (cplx (rename e a) (rename e b)) := by
  rw [cplx_rename]
  exact (MulEquiv.irreducible_iff (renameEquiv ℂ e)).mpr hG

/-- Renaming the variables along an equivalence is a linear homomorphism with real coefficients
which keeps `a + i b` irreducible and `a`, `b` linearly independent. -/
theorem exists_real_linear_of_equiv {σ τ : Type*} (e : σ ≃ τ) (a b : MvPolynomial σ ℝ)
    (hG : Irreducible (cplx a b)) :
    ∃ φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial τ ℝ,
      IsLinearHom φ ∧ Irreducible (cplx (φ a) (φ b)) ∧
        (IndepPair a b → IndepPair (φ a) (φ b)) :=
  ⟨rename e, isLinearHom_rename e, irreducible_cplx_rename e hG,
    fun hind ↦ hind.map _ (rename_injective e e.injective)⟩

/-- Composing reductions: if a linear homomorphism with real coefficients takes `a`, `b` to a pair
with `a + i b` irreducible (and keeps independence), and every such pair can be reduced further,
then so can `a`, `b`. -/
theorem exists_real_linear_comp {σ τ υ : Type*} {a b : MvPolynomial σ ℝ}
    (h₁ : ∃ φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial τ ℝ,
      IsLinearHom φ ∧ Irreducible (cplx (φ a) (φ b)) ∧
        (IndepPair a b → IndepPair (φ a) (φ b)))
    (h₂ : ∀ a' b' : MvPolynomial τ ℝ, Irreducible (cplx a' b') →
      ∃ ψ : MvPolynomial τ ℝ →ₐ[ℝ] MvPolynomial υ ℝ,
        IsLinearHom ψ ∧ Irreducible (cplx (ψ a') (ψ b')) ∧
          (IndepPair a' b' → IndepPair (ψ a') (ψ b'))) :
    ∃ φ : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial υ ℝ,
      IsLinearHom φ ∧ Irreducible (cplx (φ a) (φ b)) ∧
        (IndepPair a b → IndepPair (φ a) (φ b)) := by
  obtain ⟨φ, hφ, hirr, hind⟩ := h₁
  obtain ⟨ψ, hψ, hirr', hind'⟩ := h₂ _ _ hirr
  exact ⟨ψ.comp φ, hψ.comp hφ, hirr', fun h ↦ hind' (hind h)⟩

/-- **Reduction to three variables with real data.** Let `a`, `b` be real polynomials in `N + 3`
variables with `a + i b` irreducible over `ℂ`. Then there is a linear homomorphism `φ` with real
coefficients to the polynomial ring in three variables with `φ a + i φ b` irreducible over `ℂ`,
and `φ a`, `φ b` linearly independent if `a`, `b` are. -/
theorem exists_real_linear_to_three :
    ∀ (N : ℕ) (ι : Type) [Finite ι], Nat.card ι = N + 3 →
      ∀ a b : MvPolynomial ι ℝ, Irreducible (cplx a b) →
        ∃ φ : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ,
          IsLinearHom φ ∧ Irreducible (cplx (φ a) (φ b)) ∧
            (IndepPair a b → IndepPair (φ a) (φ b)) := by
  intro N
  induction N with
  | zero =>
    intro ι _ hcard a b hG
    exact exists_real_linear_of_equiv (Finite.equivFinOfCardEq hcard) a b hG
  | succ N ih =>
    intro ι _ hcard a b hG
    have hc : Nat.card (Option ((Fin (N + 1) ⊕ Unit) ⊕ Unit)) = N + 1 + 3 := by
      rw [Nat.card_eq_fintype_card]
      simp
    have hc' : Nat.card (Option (Fin (N + 1) ⊕ Unit)) = N + 3 := by
      rw [Nat.card_eq_fintype_card]
      simp
    exact exists_real_linear_comp (exists_real_linear_comp (exists_real_linear_of_equiv
      ((Finite.equivFinOfCardEq hcard).trans (Finite.equivFinOfCardEq hc).symm) a b hG)
      (exists_real_linear_step N)) (ih _ hc')

end Bertini
