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

public import FormalConjecturesForMathlib.Algebra.Group.MixedDiff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Functions of Fréchet degree at most `d`

A function `f : E → ℝ` on an additive group has *Fréchet degree at most `d`* if all its mixed
differences `Δ_{h 0} ⋯ Δ_{h d} f` of order `d + 1` vanish (Fréchet 1909). On `ℝⁿ` the continuous
such functions are exactly the polynomials of total degree at most `d`; here we record the
elementary closure properties and the easy direction.

## Main statements

* `mixedDiff_sub_shift`: a mixed difference of `x ↦ f (x + k) - f x` is a difference of mixed
  differences of `f`.
* `FrechetDegreeLE.sub_shift`: the difference `x ↦ f (x + k) - f x` lowers the degree by one.
* `frechetDegreeLE_zero_iff`: the functions of degree `≤ 0` are the constants.
* `FrechetDegreeLE.mono`, `FrechetDegreeLE.add`, `FrechetDegreeLE.const_smul`,
  `FrechetDegreeLE.comp_addMonoidHom`: closure properties.
* `MvPolynomial.exists_polynomial_eval_line`: the restriction of a polynomial to a line is a
  polynomial in one variable of degree at most the total degree.
* `MvPolynomial.frechetDegreeLE_eval`: a polynomial function on `σ → ℝ` has Fréchet degree at most
  its total degree.

## References

* M. Fréchet, *Une définition fonctionnelle des polynomes*, Nouv. Ann. Math. (4) 9 (1909).
-/

@[expose] public section

open Finset

section AddCommGroup

variable {E E' : Type*} [AddCommGroup E] [AddCommGroup E']

/-- A function has *Fréchet degree at most `d`* if all its mixed differences of order `d + 1`
vanish. -/
def FrechetDegreeLE (d : ℕ) (f : E → ℝ) : Prop :=
  ∀ (h : ℕ → E) (x : E), mixedDiff (d + 1) h f x = 0

theorem mixedDiff_sub_shift (n : ℕ) (h : ℕ → E) (k : E) (f : E → ℝ) (x : E) :
    mixedDiff n h (fun y ↦ f (y + k) - f y) x = mixedDiff n h f (x + k) - mixedDiff n h f x := by
  unfold mixedDiff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [mul_sub, add_right_comm]

/-- A mixed difference of order `n` only depends on the first `n` increments. -/
theorem mixedDiff_congr (n : ℕ) {h h' : ℕ → E} (hh : ∀ i < n, h i = h' i) (f : E → ℝ) (x : E) :
    mixedDiff n h f x = mixedDiff n h' f x := by
  unfold mixedDiff
  refine sum_congr rfl fun S hS ↦ ?_
  congr 3
  exact sum_congr rfl fun i hi ↦ hh i (mem_range.1 (mem_powerset.1 hS hi))

theorem mixedDiff_add (n : ℕ) (h : ℕ → E) (f g : E → ℝ) (x : E) :
    mixedDiff n h (f + g) x = mixedDiff n h f x + mixedDiff n h g x := by
  unfold mixedDiff
  rw [← sum_add_distrib]
  exact sum_congr rfl fun S _ ↦ by rw [Pi.add_apply, mul_add]

theorem mixedDiff_const_smul (n : ℕ) (h : ℕ → E) (c : ℝ) (f : E → ℝ) (x : E) :
    mixedDiff n h (c • f) x = c * mixedDiff n h f x := by
  unfold mixedDiff
  rw [mul_sum]
  exact sum_congr rfl fun S _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem mixedDiff_comp_addMonoidHom (n : ℕ) (g : E' →+ E) (h : ℕ → E') (f : E → ℝ) (x : E') :
    mixedDiff n h (f ∘ g) x = mixedDiff n (g ∘ h) f (g x) := by
  unfold mixedDiff
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Function.comp_apply, map_add, map_sum]
  rfl

namespace FrechetDegreeLE

variable {d : ℕ} {f g : E → ℝ}

/-- The difference `x ↦ f (x + k) - f x` of a function of degree `≤ d + 1` has degree `≤ d`. -/
theorem sub_shift (hf : FrechetDegreeLE (d + 1) f) (k : E) :
    FrechetDegreeLE d (fun x ↦ f (x + k) - f x) := by
  intro h x
  rw [mixedDiff_sub_shift]
  have h1 := hf (Function.update h (d + 1) k) x
  rw [mixedDiff_succ, Function.update_self] at h1
  have hc : ∀ i < d + 1, Function.update h (d + 1) k i = h i := fun i hi ↦
    Function.update_of_ne (by omega) _ _
  rwa [mixedDiff_congr (d + 1) hc, mixedDiff_congr (d + 1) hc] at h1

theorem succ (hf : FrechetDegreeLE d f) : FrechetDegreeLE (d + 1) f := fun h x ↦ by
  rw [mixedDiff_succ, hf, hf, sub_zero]

theorem mono (hf : FrechetDegreeLE d f) {d' : ℕ} (hd : d ≤ d') : FrechetDegreeLE d' f := by
  induction d', hd using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact ih.succ

theorem add (hf : FrechetDegreeLE d f) (hg : FrechetDegreeLE d g) : FrechetDegreeLE d (f + g) :=
  fun h x ↦ by rw [mixedDiff_add, hf, hg, add_zero]

theorem const_smul (hf : FrechetDegreeLE d f) (c : ℝ) : FrechetDegreeLE d (c • f) :=
  fun h x ↦ by rw [mixedDiff_const_smul, hf, mul_zero]

theorem comp_addMonoidHom (hf : FrechetDegreeLE d f) (φ : E' →+ E) :
    FrechetDegreeLE d (f ∘ φ) :=
  fun h x ↦ by rw [mixedDiff_comp_addMonoidHom, hf]

theorem eq_of_zero (hf : FrechetDegreeLE 0 f) (x y : E) : f x = f y := by
  have h1 := hf (fun _ ↦ y - x) x
  rw [mixedDiff_succ, mixedDiff_zero, mixedDiff_zero, add_sub_cancel] at h1
  linarith

end FrechetDegreeLE

/-- The functions of Fréchet degree `≤ 0` are the constants. -/
theorem frechetDegreeLE_zero_iff {f : E → ℝ} : FrechetDegreeLE 0 f ↔ ∀ x y, f x = f y := by
  refine ⟨FrechetDegreeLE.eq_of_zero, fun hf h x ↦ ?_⟩
  rw [mixedDiff_succ, mixedDiff_zero, mixedDiff_zero, hf (x + h 0) x, sub_self]

theorem frechetDegreeLE_const (d : ℕ) (c : ℝ) : FrechetDegreeLE d (fun _ : E ↦ c) :=
  (frechetDegreeLE_zero_iff.2 fun _ _ ↦ rfl).mono (Nat.zero_le d)

end AddCommGroup

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The restriction of a polynomial to a line `t ↦ x + t k` is a polynomial in one variable of
degree at most the total degree. -/
theorem exists_polynomial_eval_line (W : MvPolynomial σ R) (x k : σ → R) :
    ∃ P : Polynomial R, P.natDegree ≤ W.totalDegree ∧
      ∀ t : R, eval (fun i ↦ x i + t * k i) W = P.eval t := by
  set g : σ → Polynomial R := fun i ↦ Polynomial.C (x i) + Polynomial.C (k i) * Polynomial.X
  refine ⟨eval₂ Polynomial.C g W, ?_, fun t ↦ ?_⟩
  · rw [eval₂_eq']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hg : ∀ i, (g i).natDegree ≤ 1 := fun i ↦ by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    calc ∑ i, (g i ^ m i).natDegree ≤ ∑ i, m i := sum_le_sum fun i _ ↦
          (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))
      _ ≤ W.totalDegree := by
          have := le_totalDegree hm
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
  · rw [polynomial_eval_eval₂]
    have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id R := by
      ext a
      simp
    rw [hid, eval, coe_eval₂Hom]
    congr 1
    funext i
    simp [g]
    ring

/-- A polynomial function on `σ → ℝ` has Fréchet degree at most its total degree. -/
theorem frechetDegreeLE_eval (W : MvPolynomial σ ℝ) :
    FrechetDegreeLE W.totalDegree (fun x : σ → ℝ ↦ eval x W) := by
  intro h x
  refine mixedDiff_eq_zero_of_pure (fun y k ↦ ?_) h x
  obtain ⟨P, hP, hPt⟩ := exists_polynomial_eval_line W y k
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P)
    (n := W.totalDegree + 1) (by omega)) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h0
  rw [← h0]
  refine sum_congr rfl fun j _ ↦ ?_
  have hev : eval (y + (j : ℝ) • k) W = P.eval (j : ℝ) := by
    rw [← hPt]
    rfl
  rw [hev, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul]
  push_cast
  ring

end MvPolynomial
