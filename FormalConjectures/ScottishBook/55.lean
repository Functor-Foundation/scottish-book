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

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 55 (S. Mazur)

*References:*
- [Mau15] R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 55,
  p. 131 (the entry and Auerbach's addendum of 3 August 1935; there is no commentary).
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 55 and the
  addendum ("In the case of Euclidean spaces, a solution for a finite system of polynomials: There
  exists a linear substitution with the determinant ≠ 0 under which all the polynomials of the given
  system go over into polynomials depending on a smaller number of the given variables. (Studia
  Math. 5)").
- [Au34] H. Auerbach, *Un théorème sur les polynômes à n variables*, Studia Math. 5 (1934) 171–173
  (the reference of the addendum, as identified in [Pe97]; not checked against Studia).
- [Pe97] V. Pestov, *Two 1935 questions of Mazur about polynomials in Banach spaces: a
  counter-example*, Research Report RP-97-223, VUW (1997), arXiv:funct-an/9705002 (no journal
  reference).
-/
@[expose] public section

namespace ScottishBook55

/-- Evaluation of a polynomial on `ℝⁿ` at a point of Euclidean space. -/
noncomputable def ev {n : ℕ} (W : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) W

/--
A polynomial `W(x)` on an `n`-dimensional space (or a Banach space) is bounded in an
`ε`-neighbourhood of an unbounded set `R`. Is there a polynomial `V` and a polynomial of first
degree `φ` such that `W(x) = V(φ(x))` and `φ(R)` is bounded?

We state the positive answer for a single real polynomial on Euclidean `ℝⁿ` (any norm on `ℝⁿ` gives
the same statement); `R` need not be unbounded (for bounded `R` take `φ = id`). Auerbach's addendum
[Ul77, Mau15, Au34] covers finite systems of polynomials (`variants.system`) and, according to
[Pe97], also the complex case (not stated here). In Banach spaces the answer is negative according
to Pestov [Pe97]: a continuous scalar polynomial of degree 2 on `ℓ²` (not homogeneous) is bounded on
a neighbourhood of an unbounded set `R` but unbounded on `R/2`, so it does not factor as asked; this
also answers Problem 75 negatively (`ScottishBook75.scottish_book_75.variants.banach`). Not stated
here: polynomials on Banach spaces.
-/
@[category research solved, question, AMS 12 46]
theorem scottish_book_55 (n : ℕ) (W : MvPolynomial (Fin n) ℝ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (hε : 0 < ε) (hW : Bornology.IsBounded (ev W '' Metric.thickening ε R)) :
    ∃ (m : ℕ) (φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
      (V : MvPolynomial (Fin m) ℝ),
      (∀ x, ev W x = ev V (φ x)) ∧ Bornology.IsBounded (φ '' R) := by
  sorry

/--
The addendum's case, a finite system of polynomials, in our reading [Ul77, Mau15]: if every `Wᵢ`
is bounded on the `ε`-neighbourhood of `R`, there is one surjective linear map `φ : ℝⁿ → ℝᵐ`
(a linear substitution with nonzero determinant followed by forgetting `n - m` variables) and
polynomials `Vᵢ` with `Wᵢ = Vᵢ ∘ φ` and `φ(R)` bounded; if `R` is unbounded, then `m < n`, i.e. the
polynomials depend on a smaller number of variables.
-/
@[category research solved, AMS 12 46]
theorem scottish_book_55.variants.system (n k : ℕ) (W : Fin k → MvPolynomial (Fin n) ℝ)
    (R : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (hε : 0 < ε)
    (hW : ∀ i, Bornology.IsBounded (ev (W i) '' Metric.thickening ε R)) :
    ∃ (m : ℕ) (φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
      (V : Fin k → MvPolynomial (Fin m) ℝ), Function.Surjective φ ∧
      (∀ i x, ev (W i) x = ev (V i) (φ x)) ∧ Bornology.IsBounded (φ '' R) ∧
      (¬ Bornology.IsBounded R → m < n) := by
  sorry

end ScottishBook55
