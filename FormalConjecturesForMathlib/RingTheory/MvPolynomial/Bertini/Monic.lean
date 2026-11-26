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

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
/-!
# Bertini-type theorem, step 6: making a polynomial monic in one variable

Over an infinite field, a nonzero polynomial `f` of total degree `d` becomes, after a linear change
of coordinates, a polynomial whose leading coefficient with respect to one variable is a nonzero
constant. This file proves the two ingredients: a substitution by polynomials of total degree `≤ 1`
does not increase the total degree (`totalDegree_aeval_le`), and there is a direction `v` in which
the restriction of `f` to the line `K v` has degree exactly `d` (`exists_lineHom_coeff_ne_zero`).
The coefficient of `T^d` is the value at `v` of the part of `f` of degree `d` (`coeff_lineHom`),
which is nonzero (`sum_monomial_filter_totalDegree_ne_zero`), so a suitable `v` is given by
`MvPolynomial.exists_forall_mem_eval_ne_zero`: a nonzero polynomial over a domain does not vanish
at some point with coordinates in a given infinite set.
-/

@[expose] public section

/-- A nonzero multivariate polynomial over an integral domain does not vanish at some point all of
whose coordinates lie in a given infinite set. -/
theorem MvPolynomial.exists_forall_mem_eval_ne_zero {R σ : Type*} [CommRing R] [IsDomain R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) {s : Set R} (hs : s.Infinite) :
    ∃ v : σ → R, (∀ j, v j ∈ s) ∧ MvPolynomial.eval v p ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hp (MvPolynomial.funext_set (fun _ ↦ s) (fun _ ↦ hs) fun x hx ↦ ?_)
  rw [hcon x fun j ↦ hx j (Set.mem_univ j), map_zero]

namespace Bertini

open MvPolynomial

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Substituting polynomials of total degree `≤ 1` does not increase the total degree. -/
theorem totalDegree_aeval_le (g : σ → MvPolynomial τ K) (hg : ∀ j, (g j).totalDegree ≤ 1)
    (p : MvPolynomial σ K) : (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (le_totalDegree hm)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))

/-- Restriction to the line through the origin in the direction `v`: `x_j ↦ v_j T`. -/
noncomputable def lineHom (v : σ → K) : MvPolynomial σ K →ₐ[K] Polynomial K :=
  aeval fun j ↦ Polynomial.C (v j) * Polynomial.X

lemma lineHom_monomial (v : σ → K) (m : σ →₀ ℕ) (c : K) :
    lineHom v (monomial m c) =
      Polynomial.C (c * m.prod fun j e ↦ v j ^ e) * Polynomial.X ^ (m.sum fun _ e ↦ e) := by
  rw [lineHom, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.sum, Polynomial.algebraMap_eq,
    map_mul, mul_assoc, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_pow, map_pow]

/-- The coefficient of `T^d` of the restriction of `f` to the line `K v` is the value at `v` of
the part of `f` of degree `d`. -/
lemma coeff_lineHom (v : σ → K) (f : MvPolynomial σ K) (d : ℕ) :
    (lineHom v f).coeff d = eval v (∑ m ∈ f.support with (m.sum fun _ e ↦ e) = d,
      monomial m (coeff m f)) := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lineHom_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · rw [eval_monomial]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The part of top degree `f.totalDegree` of a nonzero polynomial `f` is nonzero. -/
theorem sum_monomial_filter_totalDegree_ne_zero {f : MvPolynomial σ K} (hf : f ≠ 0) :
    (∑ m ∈ f.support with (m.sum fun _ e ↦ e) = f.totalDegree, monomial m (coeff m f)) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀, hdeg⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
    fun s ↦ s.sum fun _ e ↦ e
  intro h0
  have h1 := congrArg (coeff m₀) h0
  simp only [coeff_sum, coeff_monomial, coeff_zero] at h1
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hm₀, hdeg.symm⟩)] at h1
  exact (mem_support_iff.mp hm₀) h1

/-- A nonzero polynomial `f` of total degree `d` has a direction `v` with coordinates in a given
infinite set `s` and a prescribed coordinate `v j₀ ≠ 0`, such that the restriction of `f` to the
line `K v` has a nonzero coefficient at `T^d`. -/
theorem exists_lineHom_coeff_ne_zero_of_infinite (f : MvPolynomial σ K) (hf : f ≠ 0) (j₀ : σ)
    (s : Set K) (hs : s.Infinite) :
    ∃ v : σ → K, (∀ j, v j ∈ s) ∧ v j₀ ≠ 0 ∧ (lineHom v f).coeff f.totalDegree ≠ 0 := by
  obtain ⟨v, hvs, hv⟩ := MvPolynomial.exists_forall_mem_eval_ne_zero
    (mul_ne_zero (sum_monomial_filter_totalDegree_ne_zero hf) (X_ne_zero j₀)) hs
  rw [map_mul, eval_X] at hv
  refine ⟨v, hvs, right_ne_zero_of_mul hv, ?_⟩
  rw [coeff_lineHom]
  exact left_ne_zero_of_mul hv

/-- Over an infinite field, a nonzero polynomial `f` of total degree `d` has a direction `v`, with
a prescribed coordinate `v j₀ ≠ 0`, such that the restriction of `f` to the line `K v` has a
nonzero coefficient at `T^d`. -/
theorem exists_lineHom_coeff_ne_zero [Infinite K] (f : MvPolynomial σ K) (hf : f ≠ 0) (j₀ : σ) :
    ∃ v : σ → K, v j₀ ≠ 0 ∧ (lineHom v f).coeff f.totalDegree ≠ 0 := by
  obtain ⟨v, -, hv0, hv⟩ :=
    exists_lineHom_coeff_ne_zero_of_infinite f hf j₀ Set.univ Set.infinite_univ
  exact ⟨v, hv0, hv⟩

section shear

variable {ι₀ : Type*}

/-- The shear `x_i ↦ x_i + v_i x₀`, `x₀ ↦ v₀ x₀`, where `x₀` is the variable `none`. -/
noncomputable def shear (v : Option ι₀ → K) :
    MvPolynomial (Option ι₀) K →ₐ[K] MvPolynomial (Option ι₀) K :=
  aeval fun j ↦ Option.elim j (C (v none) * X none) fun i ↦ X (some i) + C (v (some i)) * X none

/-- The inverse of the shear (for `v none ≠ 0`). -/
noncomputable def shearInv (v : Option ι₀ → K) :
    MvPolynomial (Option ι₀) K →ₐ[K] MvPolynomial (Option ι₀) K :=
  aeval fun j ↦ Option.elim j (C (v none)⁻¹ * X none)
    fun i ↦ X (some i) - C (v (some i) * (v none)⁻¹) * X none

theorem shearInv_comp_shear {v : Option ι₀ → K} (hv : v none ≠ 0) :
    (shearInv v).comp (shear v) = AlgHom.id K (MvPolynomial (Option ι₀) K) := by
  have h1 : (C (v none) * C (v none)⁻¹ : MvPolynomial (Option ι₀) K) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hv, C_1]
  refine algHom_ext fun j ↦ ?_
  cases j with
  | none =>
    simp only [AlgHom.comp_apply, shear, shearInv, aeval_X, Option.elim_none, map_mul, aeval_C,
      algebraMap_eq, AlgHom.id_apply]
    linear_combination (X none) * h1
  | some i =>
    simp only [AlgHom.comp_apply, shear, shearInv, aeval_X, Option.elim_some, Option.elim_none,
      map_add, map_mul, aeval_C, algebraMap_eq, AlgHom.id_apply]
    ring

theorem shear_comp_shearInv {v : Option ι₀ → K} (hv : v none ≠ 0) :
    (shear v).comp (shearInv v) = AlgHom.id K (MvPolynomial (Option ι₀) K) := by
  have h1 : (C (v none)⁻¹ * C (v none) : MvPolynomial (Option ι₀) K) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hv, C_1]
  refine algHom_ext fun j ↦ ?_
  cases j with
  | none =>
    simp only [AlgHom.comp_apply, shear, shearInv, aeval_X, Option.elim_none, map_mul, aeval_C,
      algebraMap_eq, AlgHom.id_apply]
    linear_combination (X none) * h1
  | some i =>
    simp only [AlgHom.comp_apply, shear, shearInv, aeval_X, Option.elim_some, Option.elim_none,
      map_sub, map_mul, aeval_C, algebraMap_eq, AlgHom.id_apply]
    linear_combination (-(C (v (some i)) * X none)) * h1

/-- The shear as an algebra automorphism. -/
noncomputable def shearEquiv {v : Option ι₀ → K} (hv : v none ≠ 0) :
    MvPolynomial (Option ι₀) K ≃ₐ[K] MvPolynomial (Option ι₀) K :=
  AlgEquiv.ofAlgHom (shear v) (shearInv v) (shear_comp_shearInv hv) (shearInv_comp_shear hv)

/-- The shear does not increase the total degree. -/
theorem totalDegree_shear_le (v : Option ι₀ → K) (p : MvPolynomial (Option ι₀) K) :
    (shear v p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le _ (fun j ↦ ?_) p
  cases j with
  | none =>
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  | some i =>
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree_X]

/-- The degree of a monomial splits into the exponent of `none` and the degree of the rest. -/
lemma sum_option (m : Option ι₀ →₀ ℕ) :
    (m.sum fun _ e ↦ e) = m none + m.some.sum fun _ e ↦ e :=
  m.sum_option_index _ (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- As a polynomial in the variable `none`, `P` has degree at most its total degree. -/
theorem natDegree_optionEquivLeft_le (P : MvPolynomial (Option ι₀) K) :
    (optionEquivLeft K ι₀ P).natDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [optionEquivLeft_monomial]
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  have h1 := le_totalDegree hm
  rw [sum_option] at h1
  omega

/-- The coefficient of `x₀^k` for `k` at least the total degree is a constant. -/
theorem totalDegree_coeff_optionEquivLeft (P : MvPolynomial (Option ι₀) K) {k : ℕ}
    (hk : P.totalDegree ≤ k) : ((optionEquivLeft K ι₀ P).coeff k).totalDegree = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
  split_ifs with h
  · refine (totalDegree_monomial_le _ _).trans ?_
    change (m.some.sum fun _ e ↦ e) ≤ 0
    have h1 := le_totalDegree hm
    rw [sum_option] at h1
    omega
  · rw [totalDegree_zero]

/-- Evaluation of the coefficients at the origin turns the shear into the restriction to the
line `K v`. -/
theorem mapAlgHom_optionEquivLeft_shear (v : Option ι₀ → K) :
    (Polynomial.mapAlgHom (aeval (fun _ : ι₀ ↦ (0 : K)))).comp
      ((optionEquivLeft K ι₀ : MvPolynomial (Option ι₀) K →ₐ[K] _).comp (shear v)) =
      lineHom v := by
  refine algHom_ext fun j ↦ ?_
  cases j with
  | none => simp [shear, lineHom]
  | some i => simp [shear, lineHom]

/-- If the restriction of `f` to the line `K v` has a nonzero coefficient at `T^d`, `d` the total
degree of `f`, then after the shear by `v` the leading coefficient of `f` with respect to `x₀` is
a nonzero constant. -/
theorem shear_leadingCoeff (v : Option ι₀ → K) (f : MvPolynomial (Option ι₀) K)
    (hv : (lineHom v f).coeff f.totalDegree ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ (optionEquivLeft K ι₀ (shear v f)).leadingCoeff = C a := by
  set F := optionEquivLeft K ι₀ (shear v f) with hF
  have hcoeff : F.coeff f.totalDegree ≠ 0 := by
    intro h0
    apply hv
    rw [← mapAlgHom_optionEquivLeft_shear v]
    simp only [AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
    change aeval (fun _ : ι₀ ↦ (0 : K)) (F.coeff f.totalDegree) = 0
    rw [h0, map_zero]
  have hle : F.natDegree ≤ f.totalDegree :=
    (natDegree_optionEquivLeft_le _).trans (totalDegree_shear_le v f)
  have hdeg : F.natDegree = f.totalDegree :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have hconst := totalDegree_coeff_optionEquivLeft (shear v f) (totalDegree_shear_le v f)
  rw [totalDegree_eq_zero_iff_eq_C] at hconst
  refine ⟨coeff 0 (F.coeff f.totalDegree), fun h0 ↦ hcoeff ?_, ?_⟩
  · rw [hF, hconst, ← hF, h0, C_0]
  · rw [Polynomial.leadingCoeff, hdeg]
    exact hconst

/-- **Making a polynomial monic in one variable.** Over an infinite field, for a nonzero
polynomial `f` there is a shear `x_i ↦ x_i + v_i x₀`, `x₀ ↦ v₀ x₀` with `v₀ ≠ 0` after which the
leading coefficient of `f` with respect to `x₀` is a nonzero constant. -/
theorem exists_shear_leadingCoeff [Infinite K] (f : MvPolynomial (Option ι₀) K) (hf : f ≠ 0) :
    ∃ v : Option ι₀ → K, v none ≠ 0 ∧ ∃ a : K, a ≠ 0 ∧
      (optionEquivLeft K ι₀ (shear v f)).leadingCoeff = C a := by
  obtain ⟨v, hv0, hv⟩ := exists_lineHom_coeff_ne_zero f hf none
  exact ⟨v, hv0, shear_leadingCoeff v f hv⟩

end shear

end Bertini
