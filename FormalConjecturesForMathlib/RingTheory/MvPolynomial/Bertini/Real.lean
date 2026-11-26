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

public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Specialize
public import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Transcendental
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Classes
/-!
# Bertini-type theorem, real case: descent from `ℂ` to `ℝ`

Step R1 of the Bertini argument. Polynomials over `ℝ` are compared with their images over
`ℂ` (`toC`). This file provides conjugation of coefficients (`conjP`), real and imaginary parts
(`reP`, `imP`), and the first descent statements: divisibility, units and irreducibility descend
from `ℂ` to `ℝ` (`dvd_of_toC_dvd`, `isUnit_of_isUnit_toC`, `irreducible_of_irreducible_toC`).

Irreducibility of the norm `a² + b²` (`irreducible_sq_add_sq`) uses `sq_add_sq_ne_zero`,
`sq_add_sq_dvd_of_cplx_dvd` (a real multiple of `a + i b` is a multiple of `a² + b²`) and the
general criterion `irreducible_of_forall_mul_eq_dvd`.

The descent `irreducible_toC_or_sq_add_sq` takes an irreducible factor `g` of `f` over `ℂ`: if
`g` divides its conjugate, `irreducible_toC_of_dvd_conjP` applies; otherwise
`reP_sq_add_imP_sq_dvd_of_not_dvd_conjP` and `exists_sq_add_sq_of_not_dvd_conjP` give the form
`r (a² + b²)`.

The case of a factor dividing its conjugate (`exists_real_of_dvd_conjP`) uses
`exists_conjP_eq_mul_C` (the quotient is a constant), `exists_eq_C_mul_of_relations` (the two
real linear relations force `a = c b`), `cplx_eq_C_mul_toC` and the general field lemma
`MvPolynomial.eq_C_neg_div_mul_of_C_mul_add_C_mul_eq_zero`. Conversely, if `a`, `b` are linearly
dependent, then `a + i b` divides its conjugate (`dvd_conjP_of_not_indep`): it is a nonzero
constant times a real polynomial (`cplx_eq_C_mul_toC`, `cplx_eq_C_mul_toC_of_eq_C_mul`), and such
a polynomial divides its conjugate (`conjP_C_mul_toC`, `C_mul_toC_dvd_conjP`).
-/

@[expose] public section

namespace Bertini

open MvPolynomial

variable {σ : Type*}

/-- Base change of a real polynomial to `ℂ`. -/
noncomputable abbrev toC : MvPolynomial σ ℝ →+* MvPolynomial σ ℂ :=
  map (algebraMap ℝ ℂ)

lemma toC_injective : Function.Injective (toC (σ := σ)) :=
  map_injective _ (algebraMap ℝ ℂ).injective

/-- Complex conjugation of the coefficients. -/
noncomputable def conjP : MvPolynomial σ ℂ ≃+* MvPolynomial σ ℂ :=
  mapEquiv σ (starRingAut : ℂ ≃+* ℂ)

lemma coeff_conjP (g : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    coeff m (conjP g) = (starRingEnd ℂ) (coeff m g) := by
  simp [conjP, coeff_map]

lemma conjP_toC (p : MvPolynomial σ ℝ) : conjP (toC p) = toC p := by
  ext m
  simp [coeff_conjP, coeff_map]

lemma conjP_conjP (g : MvPolynomial σ ℂ) : conjP (conjP g) = g := by
  ext m
  simp [coeff_conjP]

/-- The real part of a complex polynomial. -/
noncomputable def reP (g : MvPolynomial σ ℂ) : MvPolynomial σ ℝ := coeffMap Complex.reLm g

/-- The imaginary part of a complex polynomial. -/
noncomputable def imP (g : MvPolynomial σ ℂ) : MvPolynomial σ ℝ := coeffMap Complex.imLm g

lemma coeff_reP (g : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : coeff m (reP g) = (coeff m g).re := by
  rw [reP, coeff_coeffMap]; rfl

lemma coeff_imP (g : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : coeff m (imP g) = (coeff m g).im := by
  rw [imP, coeff_coeffMap]; rfl

lemma reP_toC (p : MvPolynomial σ ℝ) : reP (toC p) = p := by
  ext m
  simp [coeff_reP, coeff_map]

lemma imP_toC (p : MvPolynomial σ ℝ) : imP (toC p) = 0 := by
  ext m
  simp [coeff_imP, coeff_map]

/-- Every complex polynomial is `a + i b` with `a`, `b` real. -/
lemma toC_reP_add (g : MvPolynomial σ ℂ) :
    toC (reP g) + C Complex.I * toC (imP g) = g := by
  ext m
  simp only [coeff_add, coeff_map, coeff_reP, coeff_C_mul, coeff_imP]
  rw [mul_comm]
  exact Complex.re_add_im _

/-- The real part is linear over real polynomials. -/
lemma reP_toC_mul (p : MvPolynomial σ ℝ) (h : MvPolynomial σ ℂ) :
    reP (toC p * h) = p * reP h := by
  classical
  ext m
  rw [coeff_reP, coeff_mul, coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_map, coeff_reP]
  exact Complex.re_ofReal_mul _ _

/-- Divisibility descends from `ℂ` to `ℝ`. -/
theorem dvd_of_toC_dvd {p q : MvPolynomial σ ℝ} (h : toC q ∣ toC p) : q ∣ p := by
  obtain ⟨w, hw⟩ := h
  exact ⟨reP w, by rw [← reP_toC_mul, ← hw, reP_toC]⟩

/-- Units descend from `ℂ` to `ℝ`. -/
theorem isUnit_of_isUnit_toC {p : MvPolynomial σ ℝ} (h : IsUnit (toC p)) : IsUnit p := by
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at h; exact not_isUnit_zero h
  refine isUnit_of_totalDegree_eq_zero hp0 ?_
  rw [← totalDegree_map_inj _ (algebraMap ℝ ℂ).injective p]
  exact (isUnit_iff_totalDegree_of_isReduced.mp h).2

/-- Irreducibility descends from `ℂ` to `ℝ`. -/
theorem irreducible_of_irreducible_toC {p : MvPolynomial σ ℝ} (h : Irreducible (toC p)) :
    Irreducible p := by
  rw [irreducible_iff]
  refine ⟨fun hu ↦ h.not_isUnit (hu.map toC), fun u v huv ↦ ?_⟩
  have h1 : toC p = toC u * toC v := by rw [huv, map_mul]
  rcases h.isUnit_or_isUnit h1 with hu | hv
  · exact Or.inl (isUnit_of_isUnit_toC hu)
  · exact Or.inr (isUnit_of_isUnit_toC hv)

/-- The complex polynomial `a + i b` with real `a`, `b`. -/
noncomputable def cplx (a b : MvPolynomial σ ℝ) : MvPolynomial σ ℂ :=
  toC a + C Complex.I * toC b

lemma cplx_reP_imP (g : MvPolynomial σ ℂ) : cplx (reP g) (imP g) = g := toC_reP_add g

lemma conjP_C (z : ℂ) : conjP (C z : MvPolynomial σ ℂ) = C ((starRingEnd ℂ) z) := by
  simp [conjP]

lemma conjP_cplx (a b : MvPolynomial σ ℝ) :
    conjP (cplx a b) = toC a - C Complex.I * toC b := by
  rw [cplx, map_add, map_mul, conjP_toC, conjP_toC, conjP_C, Complex.conj_I, C_neg]
  ring

/-- The norm: `(a + i b)(a - i b) = a² + b²`. -/
lemma cplx_mul_conjP (a b : MvPolynomial σ ℝ) :
    cplx a b * conjP (cplx a b) = toC (a ^ 2 + b ^ 2) := by
  have hI : (C Complex.I : MvPolynomial σ ℂ) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  rw [conjP_cplx, cplx, map_add, map_pow, map_pow]
  linear_combination (-(toC b) ^ 2) * hI

/-- Over a field, a linear relation `α p + β q = 0` with `α ≠ 0` expresses `p` as a constant
multiple of `q`. -/
theorem _root_.MvPolynomial.eq_C_neg_div_mul_of_C_mul_add_C_mul_eq_zero {R : Type*} [Field R]
    {α β : R} {p q : MvPolynomial σ R} (hα : α ≠ 0) (h : C α * p + C β * q = 0) :
    p = C (-β / α) * q := by
  have h4 : (C α⁻¹ * C α : MvPolynomial σ R) = 1 := by rw [← C_mul, inv_mul_cancel₀ hα, C_1]
  rw [div_eq_inv_mul, C_mul, C_neg]
  linear_combination (C α⁻¹) * h - p * h4

/-- If `a = c b` with `c` real, then `a + i b = (c + i) b`. -/
lemma cplx_eq_C_mul_toC {a b : MvPolynomial σ ℝ} {c : ℝ} (h : a = C c * b) :
    cplx a b = C ((c : ℂ) + Complex.I) * toC b := by
  rw [h, cplx, map_mul, map_C, C_add]
  simp only [Complex.coe_algebraMap]
  ring

/-- Linear independence over `ℝ` of two real polynomials, in explicit form. -/
def IndepPair (a b : MvPolynomial σ ℝ) : Prop :=
  ∀ α β : ℝ, C α * a + C β * b = 0 → α = 0 ∧ β = 0

/-- If `a - i b = μ (a + i b)`, then `a` and `b` satisfy two real linear relations. -/
lemma relations_of_conj_eq {a b : MvPolynomial σ ℝ} {μ : ℂ}
    (h : toC a - C Complex.I * toC b = (toC a + C Complex.I * toC b) * C μ) :
    C (1 - μ.re) * a + C μ.im * b = 0 ∧ C μ.im * a + C (1 + μ.re) * b = 0 := by
  have h' : toC a - C Complex.I * toC b = C μ * (toC a + C Complex.I * toC b) := by
    rw [h, mul_comm]
  have key : ∀ m, (((coeff m a : ℝ) : ℂ) - Complex.I * ((coeff m b : ℝ) : ℂ)) =
      μ * (((coeff m a : ℝ) : ℂ) + Complex.I * ((coeff m b : ℝ) : ℂ)) := by
    intro m
    have := congrArg (coeff m) h'
    simpa [coeff_map, coeff_C_mul] using this
  constructor
  · ext m
    have h1 := congrArg Complex.re (key m)
    simp at h1
    simp only [coeff_add, coeff_C_mul, coeff_zero]
    linarith
  · ext m
    have h2 := congrArg Complex.im (key m)
    simp at h2
    simp only [coeff_add, coeff_C_mul, coeff_zero]
    linarith

/-- If `b ≠ 0` and `a`, `b` satisfy the two real linear relations of `relations_of_conj_eq`,
then `a` is a real constant multiple of `b`. -/
lemma exists_eq_C_mul_of_relations {a b : MvPolynomial σ ℝ} {x y : ℝ} (hb : b ≠ 0)
    (h1 : C (1 - x) * a + C y * b = 0) (h2 : C y * a + C (1 + x) * b = 0) :
    ∃ c : ℝ, a = C c * b := by
  by_cases hy : y = 0
  · rw [hy, C_0, zero_mul, zero_add] at h2
    rw [hy, C_0, zero_mul, add_zero] at h1
    have hx : 1 - x ≠ 0 := by
      have := C_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hb)
      linarith
    exact ⟨0, by rw [C_0, zero_mul]; exact (mul_eq_zero.mp h1).resolve_left (C_ne_zero.mpr hx)⟩
  · exact ⟨_, MvPolynomial.eq_C_neg_div_mul_of_C_mul_add_C_mul_eq_zero hy h2⟩

lemma irreducible_conjP {g : MvPolynomial σ ℂ} (hg : Irreducible g) : Irreducible (conjP g) :=
  (MulEquiv.irreducible_iff (conjP (σ := σ))).mpr hg

/-- If an irreducible complex polynomial divides its conjugate, then the quotient is a
constant. -/
lemma exists_conjP_eq_mul_C {g : MvPolynomial σ ℂ} (hg : Irreducible g) (hdvd : g ∣ conjP g) :
    ∃ μ : ℂ, conjP g = g * C μ := by
  obtain ⟨w, hw⟩ := hdvd
  obtain ⟨μ, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp
    (((irreducible_conjP hg).isUnit_or_isUnit hw).resolve_left hg.not_isUnit)
  exact ⟨μ, hw⟩

/-- If `a + i b` is irreducible and `a`, `b` are linearly independent over `ℝ`, then `a + i b`
does not divide its conjugate. -/
theorem not_dvd_conjP_of_indep {a b : MvPolynomial σ ℝ} (hG : Irreducible (cplx a b))
    (hind : IndepPair a b) : ¬ cplx a b ∣ conjP (cplx a b) := by
  intro h
  obtain ⟨μ, hw⟩ := exists_conjP_eq_mul_C hG h
  rw [conjP_cplx, cplx] at hw
  obtain ⟨h1, h2⟩ := relations_of_conj_eq hw
  have e1 := (hind _ _ h1).1
  have e2 := (hind _ _ h2).2
  linarith

/- ### The norm `a² + b²` -/

/-- In a cancellative monoid with zero, a nonzero nonunit `p` that divides one of the two factors
of every factorisation `p = a * b` is irreducible. -/
theorem _root_.irreducible_of_forall_mul_eq_dvd {M : Type*} [CommMonoidWithZero M]
    [IsCancelMulZero M] {p : M} (hp0 : p ≠ 0) (hpu : ¬ IsUnit p)
    (h : ∀ a b, p = a * b → p ∣ a ∨ p ∣ b) : Irreducible p := by
  rw [irreducible_iff]
  refine ⟨hpu, fun a b hab ↦ (h a b hab).symm.imp (fun ⟨u, hu⟩ ↦ ?_) fun ⟨u, hu⟩ ↦ ?_⟩
  · have h1 : p * (a * u) = p * 1 := by rw [mul_one, mul_left_comm, ← hu, ← hab]
    exact IsUnit.of_mul_eq_one u (mul_left_cancel₀ hp0 h1)
  · have h1 : p * (b * u) = p * 1 := by rw [mul_one, mul_comm b, ← mul_assoc, ← hu, ← hab]
    exact IsUnit.of_mul_eq_one u (mul_left_cancel₀ hp0 h1)

/-- The norm `a² + b²` of a nonzero `a + i b` is nonzero. -/
theorem sq_add_sq_ne_zero {a b : MvPolynomial σ ℝ} (h : cplx a b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have hnorm := cplx_mul_conjP a b
  rw [h0, map_zero] at hnorm
  exact mul_ne_zero h ((map_ne_zero_iff _ conjP.injective).mpr h) hnorm

/-- If `a + i b` is irreducible over `ℂ` and `a`, `b` are linearly independent over `ℝ`, then
every real polynomial divisible by `a + i b` over `ℂ` is divisible by `a² + b²` over `ℝ`. -/
theorem sq_add_sq_dvd_of_cplx_dvd {a b A : MvPolynomial σ ℝ} (hG : Irreducible (cplx a b))
    (hind : IndepPair a b) (hdvd : cplx a b ∣ toC A) : a ^ 2 + b ^ 2 ∣ A := by
  obtain ⟨h, hh⟩ := hdvd
  have hdvd' : conjP (cplx a b) ∣ cplx a b * h := by
    have := map_dvd (conjP (σ := σ)) (Dvd.intro _ hh.symm : cplx a b ∣ toC A)
    rwa [conjP_toC, hh] at this
  obtain ⟨h', hh'⟩ := ((irreducible_conjP hG).prime.dvd_or_dvd hdvd').resolve_left fun h1 ↦
    not_dvd_conjP_of_indep hG hind (by simpa [conjP_conjP] using map_dvd (conjP (σ := σ)) h1)
  exact dvd_of_toC_dvd ⟨h', by rw [← cplx_mul_conjP a b, hh, hh']; ring⟩

/-- If `a + i b` is irreducible over `ℂ` and `a`, `b` are linearly independent over `ℝ`, then
`a² + b²` is irreducible over `ℝ`. -/
theorem irreducible_sq_add_sq {a b : MvPolynomial σ ℝ} (hG : Irreducible (cplx a b))
    (hind : IndepPair a b) : Irreducible (a ^ 2 + b ^ 2) := by
  refine irreducible_of_forall_mul_eq_dvd (sq_add_sq_ne_zero hG.ne_zero)
    (fun hu ↦ hG.not_isUnit ?_) fun A B hAB ↦ ?_
  · exact isUnit_of_mul_isUnit_left (by rw [cplx_mul_conjP]; exact hu.map toC)
  · refine (hG.prime.dvd_or_dvd ?_).imp (sq_add_sq_dvd_of_cplx_dvd hG hind)
      (sq_add_sq_dvd_of_cplx_dvd hG hind)
    rw [← map_mul, ← hAB, ← cplx_mul_conjP]
    exact dvd_mul_right _ _

/- ### Linearly dependent real and imaginary parts -/

/-- Conjugating a constant multiple of a real polynomial conjugates the constant. -/
lemma conjP_C_mul_toC (z : ℂ) (p : MvPolynomial σ ℝ) :
    conjP (C z * toC p) = C ((starRingEnd ℂ) z) * toC p := by
  rw [map_mul, conjP_C, conjP_toC]

/-- A nonzero constant multiple of a real polynomial divides its conjugate. -/
lemma C_mul_toC_dvd_conjP {z : ℂ} (hz : z ≠ 0) (p : MvPolynomial σ ℝ) :
    C z * toC p ∣ conjP (C z * toC p) := by
  have hCz : (C z * C z⁻¹ : MvPolynomial σ ℂ) = 1 := by rw [← C_mul, mul_inv_cancel₀ hz, C_1]
  refine ⟨C (z⁻¹ * (starRingEnd ℂ) z), ?_⟩
  rw [conjP_C_mul_toC, C_mul]
  linear_combination (-(C ((starRingEnd ℂ) z) * toC p)) * hCz

/-- If `b = c a` with `c` real, then `a + i b = (1 + i c) a`. -/
lemma cplx_eq_C_mul_toC_of_eq_C_mul {a b : MvPolynomial σ ℝ} {c : ℝ} (h : b = C c * a) :
    cplx a b = C (1 + Complex.I * (c : ℂ)) * toC a := by
  rw [h, cplx, map_mul, map_C, C_add, C_mul, C_1]
  simp only [Complex.coe_algebraMap]
  ring

/-- If `a`, `b` are linearly dependent over `ℝ`, then `a + i b` divides its conjugate. -/
theorem dvd_conjP_of_not_indep {a b : MvPolynomial σ ℝ} (h : ¬ IndepPair a b) :
    cplx a b ∣ conjP (cplx a b) := by
  unfold IndepPair at h
  push Not at h
  obtain ⟨α, β, hrel, hne⟩ := h
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := fun h0 ↦ hne h0 hβ
    rw [hβ, C_0, zero_mul, add_zero] at hrel
    have ha : a = C 0 * b := by
      rw [C_0, zero_mul]
      exact (mul_eq_zero.mp hrel).resolve_left (C_ne_zero.mpr hα)
    rw [cplx_eq_C_mul_toC ha]
    exact C_mul_toC_dvd_conjP (by simp) b
  · rw [cplx_eq_C_mul_toC_of_eq_C_mul
      (MvPolynomial.eq_C_neg_div_mul_of_C_mul_add_C_mul_eq_zero hβ (by rwa [add_comm] at hrel))]
    exact C_mul_toC_dvd_conjP (fun h0 ↦ by simpa using congrArg Complex.re h0) a

/-- If the irreducible complex polynomial `g` divides its conjugate, then `g` is a constant
multiple of a real polynomial. -/
theorem exists_real_of_dvd_conjP {g : MvPolynomial σ ℂ} (hg : Irreducible g)
    (hdvd : g ∣ conjP g) : ∃ (r₀ : MvPolynomial σ ℝ) (z : ℂ), z ≠ 0 ∧ g = C z * toC r₀ := by
  obtain ⟨μ, hw⟩ := exists_conjP_eq_mul_C hg hdvd
  have hab : cplx (reP g) (imP g) = g := cplx_reP_imP g
  rw [← hab, conjP_cplx, cplx] at hw
  obtain ⟨h1, h2⟩ := relations_of_conj_eq hw
  by_cases hb : imP g = 0
  · refine ⟨reP g, 1, one_ne_zero, ?_⟩
    conv_lhs => rw [← hab, cplx, hb]
    rw [map_zero, mul_zero, add_zero, C_1, one_mul]
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_relations hb h1 h2
  refine ⟨imP g, (c : ℂ) + Complex.I, fun h0 ↦ ?_, hab.symm.trans (cplx_eq_C_mul_toC hc)⟩
  simpa using congrArg Complex.im h0

/- ### Descent of irreducibility -/

/-- If `f` is irreducible over `ℝ` and an irreducible factor `g` of `f` over `ℂ` divides its
conjugate, then `f` stays irreducible over `ℂ` (it is a unit times `g`). -/
theorem irreducible_toC_of_dvd_conjP {f : MvPolynomial σ ℝ} (hf : Irreducible f)
    {g : MvPolynomial σ ℂ} (hg : Irreducible g) (hgf : g ∣ toC f) (hdvd : g ∣ conjP g) :
    Irreducible (toC f) := by
  obtain ⟨r₀, z, hz, hgz⟩ := exists_real_of_dvd_conjP hg hdvd
  have hCz : (C z⁻¹ * C z : MvPolynomial σ ℂ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hz, C_1]
  have hCu : IsUnit (C z : MvPolynomial σ ℂ) := (isUnit_iff_ne_zero.mpr hz).map C
  have hCu' : IsUnit (C z⁻¹ : MvPolynomial σ ℂ) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hz)).map C
  have hr₀g : toC r₀ ∣ g := ⟨C z, by rw [hgz]; ring⟩
  obtain ⟨u, hu⟩ := dvd_of_toC_dvd (hr₀g.trans hgf)
  have hr₀u : ¬ IsUnit r₀ := fun h ↦ hg.not_isUnit (by rw [hgz]; exact hCu.mul (h.map toC))
  have hu' : IsUnit u := (hf.isUnit_or_isUnit hu).resolve_left hr₀u
  have hfg : toC f = (C z⁻¹ * toC u) * g := by
    rw [hu, map_mul, hgz]
    linear_combination (-(toC r₀ * toC u)) * hCz
  rw [hfg]
  exact (irreducible_isUnit_mul (hCu'.mul (hu'.map toC))).mpr hg

/-- If an irreducible complex polynomial `g` does not divide its conjugate, then every real
polynomial divisible by `g` over `ℂ` is divisible over `ℝ` by the norm `(re g)² + (im g)²`. -/
theorem reP_sq_add_imP_sq_dvd_of_not_dvd_conjP {g : MvPolynomial σ ℂ} (hg : Irreducible g)
    (hdvd : ¬ g ∣ conjP g) {A : MvPolynomial σ ℝ} (hgA : g ∣ toC A) :
    reP g ^ 2 + imP g ^ 2 ∣ A := by
  have hconj : conjP g ∣ toC A := by
    have := map_dvd (conjP (σ := σ)) hgA
    rwa [conjP_toC] at this
  obtain ⟨h, hh⟩ := hconj
  obtain ⟨h', hh'⟩ := (hg.prime.dvd_or_dvd (hh ▸ hgA)).resolve_left hdvd
  have hnorm := cplx_mul_conjP (reP g) (imP g)
  rw [cplx_reP_imP] at hnorm
  exact dvd_of_toC_dvd ⟨h', by rw [← hnorm, hh, hh']; ring⟩

/-- If `f` is irreducible over `ℝ` and an irreducible factor `g = a + i b` of `f` over `ℂ` does
not divide its conjugate, then `f = r (a² + b²)` with `r ≠ 0` and `a`, `b` linearly independent
over `ℝ`. -/
theorem exists_sq_add_sq_of_not_dvd_conjP {f : MvPolynomial σ ℝ} (hf : Irreducible f)
    {g : MvPolynomial σ ℂ} (hg : Irreducible g) (hgf : g ∣ toC f) (hdvd : ¬ g ∣ conjP g) :
    ∃ (a b : MvPolynomial σ ℝ) (r : ℝ), r ≠ 0 ∧
      f = C r * (a ^ 2 + b ^ 2) ∧ Irreducible (cplx a b) ∧ IndepPair a b := by
  have hab : cplx (reP g) (imP g) = g := cplx_reP_imP g
  obtain ⟨u, hu⟩ := reP_sq_add_imP_sq_dvd_of_not_dvd_conjP hg hdvd hgf
  have hnorm := cplx_mul_conjP (reP g) (imP g)
  rw [hab] at hnorm
  have hNu : ¬ IsUnit (reP g ^ 2 + imP g ^ 2) := fun hunit ↦
    hg.not_isUnit (isUnit_of_mul_isUnit_left (by rw [hnorm]; exact hunit.map toC))
  have hu' := (hf.isUnit_or_isUnit hu).resolve_left hNu
  obtain ⟨r, hr, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu'
  refine ⟨reP g, imP g, r, hr.ne_zero, by rw [hu, mul_comm], by rw [hab]; exact hg, ?_⟩
  by_contra hnind
  have := dvd_conjP_of_not_indep hnind
  rw [hab] at this
  exact hdvd this

/-- **Descent for irreducible real polynomials.** A polynomial irreducible over `ℝ` is either
irreducible over `ℂ`, or of the form `r (a² + b²)` with `r ≠ 0`, `a + i b` irreducible over `ℂ`
and `a`, `b` linearly independent over `ℝ`. -/
theorem irreducible_toC_or_sq_add_sq {f : MvPolynomial σ ℝ} (hf : Irreducible f) :
    Irreducible (toC f) ∨ ∃ (a b : MvPolynomial σ ℝ) (r : ℝ), r ≠ 0 ∧
      f = C r * (a ^ 2 + b ^ 2) ∧ Irreducible (cplx a b) ∧ IndepPair a b := by
  have hf0 : toC f ≠ 0 := (map_ne_zero_iff _ toC_injective).mpr hf.ne_zero
  have hfu : ¬ IsUnit (toC f) := fun h ↦ hf.not_isUnit (isUnit_of_isUnit_toC h)
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  by_cases hdvd : g ∣ conjP g
  · exact Or.inl (irreducible_toC_of_dvd_conjP hf hg hgf hdvd)
  · exact Or.inr (exists_sq_add_sq_of_not_dvd_conjP hf hg hgf hdvd)

end Bertini
