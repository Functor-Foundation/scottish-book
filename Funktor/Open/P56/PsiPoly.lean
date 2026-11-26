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
import Funktor.Open.P56.Lattice

/-!
# Scottish Book Problem 56: the polynomial in three variables

* `binomPoly i`: the real polynomial `x (x - 1) ⋯ (x - i + 1) / i!`, with value `C(a, i)` at a
  natural number `a`.
* `exists_linePoly`: a functional of degree `m` restricted to a rational line `y + t • θ` is given
  by a real polynomial in `t`.
* `psiPoly Q r m`: the polynomial in the variables `(n, δ, s)` built from the lattice
  representation, and `eval_psiPoly`: its value at `(n, a - n r, s)` is
  `F (y + s • θ + a • v + n • u)`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

/-- The binomial polynomial `x (x - 1) ⋯ (x - i + 1) / i!`. -/
noncomputable def binomPoly (i : ℕ) : Polynomial ℝ :=
  Polynomial.C ((i.factorial : ℝ)⁻¹) * descPochhammer ℝ i

theorem binomPoly_eval_nat (i a : ℕ) : (binomPoly i).eval (a : ℝ) = (a.choose i : ℝ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have h : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  push_cast
  field_simp

theorem eval_aeval (f : Fin 3 → ℝ) (q : MvPolynomial (Fin 3) ℝ) (P : Polynomial ℝ) :
    MvPolynomial.eval f (Polynomial.aeval q P) = P.eval (MvPolynomial.eval f q) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem exists_linePoly [AddCommGroup E] [Module ℝ E] {G : E → ℝ} {m : ℕ}
    (hG : IsOfDegree G m) (y θ : E) :
    ∃ Q : Polynomial ℝ, ∀ t : ℚ, Q.eval (t : ℝ) = G (y + (t : ℝ) • θ) := by
  obtain ⟨c, hc⟩ := hG y θ
  refine ⟨∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ), fun t ↦ ?_⟩
  rw [hc t, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun j _ ↦ by simp

/-- The polynomial in the variables `(n, δ, s) = (X 0, X 1, X 2)`. -/
noncomputable def psiPoly (Q : ℕ → ℕ → Polynomial ℝ) (r : ℝ) (m : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∑ j ∈ range (m + 1), Polynomial.aeval (MvPolynomial.X 0) (binomPoly j) *
    ∑ i ∈ range (m + 1),
      Polynomial.aeval (MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.X 1) (binomPoly i) *
        Polynomial.aeval (MvPolynomial.X 2) (Q i j)

theorem eval_psiPoly_general (Q : ℕ → ℕ → Polynomial ℝ) (r : ℝ) (m : ℕ) (ν δ s : ℝ) :
    MvPolynomial.eval ![ν, δ, s] (psiPoly Q r m) =
      ∑ j ∈ range (m + 1), (binomPoly j).eval ν *
        ∑ i ∈ range (m + 1), (binomPoly i).eval (r * ν + δ) * (Q i j).eval s := by
  unfold psiPoly
  simp only [map_sum, map_mul, eval_aeval, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- The value of `psiPoly` at `(n, a - n r, s)`. -/
theorem eval_psiPoly {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v y θ : E) (r : ℝ)
    (Q : ℕ → ℕ → Polynomial ℝ)
    (hQ : ∀ i j, ∀ t : ℚ, (Q i j).eval (t : ℝ) = latD F v (-(r • v)) i j (y + (t : ℝ) • θ))
    (a n : ℕ) (s : ℚ) :
    MvPolynomial.eval ![(n : ℝ), (a : ℝ) - n * r, (s : ℝ)] (psiPoly Q r m) =
      F (y + (s : ℝ) • θ + a • v + n • (-(r • v))) := by
  rw [eval_psiPoly_general, lattice_repr hF v (-(r • v)) (y + (s : ℝ) • θ) a n]
  have e : r * (n : ℝ) + ((a : ℝ) - n * r) = (a : ℝ) := by ring
  rw [e]
  simp only [binomPoly_eval_nat, hQ]

end Funktor.Open.P56

#print axioms Funktor.Open.P56.eval_psiPoly
