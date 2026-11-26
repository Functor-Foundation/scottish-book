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
# Scottish Book Problem 151 (Wavre)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 151.
- [Va25] I. Vasilyev, *On the zero sets of harmonic polynomials*,
  [arXiv:2506.24116](https://arxiv.org/abs/2506.24116) (2025).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open InnerProductSpace

namespace ScottishBook151

/-- The closed unit cube `[0,1]³`. -/
def cube : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The union of the twelve edges of the cube: points of the cube with at least two coordinates
in `{0, 1}`. -/
def edges : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ cube ∧ ∃ i j, i ≠ j ∧ (x i = 0 ∨ x i = 1) ∧ (x j = 0 ∨ x j = 1)}

/--
Does there exist a harmonic function, defined in a region containing a cube in its interior, which
vanishes on all the edges of the cube? (The function `f ≡ 0` is excluded.)

The region is taken open and connected; without connectedness a function that is zero near the
cube and nonzero on another component would answer the question trivially. Read literally, the
question has an elementary positive answer: `sin (π x) sin (π y) sinh (√2 π z)` is harmonic and
vanishes on every edge of `[0,1]³`. [Va25] answers the question with a nonzero harmonic
polynomial (see `variants.polynomial`); [DSZ26] reprints the problem and cites [Va25].

The entry (2nd ed., p. 250) has an unattributed addendum with its own prize: find an algebraic
function `f ≢ 0`, holomorphic on an open curve `γ` on a Riemann surface, with
`∫_γ f(z) / (z - x) dz = 0` for all `x` in some domain. It is not formalized here: the notion of
curve and the nondegeneracy conditions are not specified, and some readings are trivial.
-/
@[category research solved, question, AMS 31]
theorem scottish_book_151 :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen Ω ∧ IsConnected Ω ∧ cube ⊆ Ω ∧ HarmonicOnNhd f Ω ∧ (∀ x ∈ edges, f x = 0) ∧
        ∃ x ∈ Ω, f x ≠ 0 := by
  sorry

/-- There is a nonzero harmonic polynomial vanishing on all the edges of the cube [Va25]
(for the cube `[-1/2, 1/2]³` the polynomial `∏_{i<j} (xᵢ² - xⱼ²)` works). -/
@[category research solved, AMS 31]
theorem scottish_book_151.variants.polynomial :
    ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧
      HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (fun i ↦ x i) p)
        Set.univ ∧
      ∀ x ∈ edges, MvPolynomial.eval (fun i ↦ x i) p = 0 := by
  sorry

end ScottishBook151
