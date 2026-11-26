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
# Scottish Book Problem 15 (J. Schauder)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 15.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 70–71 and following
  (solution by C. Fefferman, for every exponent `p > n`).
-/

@[expose] public section

namespace ScottishBook15

open MeasureTheory Set

/-- The closed cube `[-1/2, 1/2]ⁿ`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := pi univ fun _ ↦ Icc (-1 / 2) (1 / 2)

/-- The open cube `(-1/2, 1/2)ⁿ`. -/
def openCube (n : ℕ) : Set (Fin n → ℝ) := pi univ fun _ ↦ Ioo (-1 / 2) (1 / 2)

/-- `u` restricted to the line through `x` parallel to the `j`-th axis. -/
def line {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ → ℝ :=
  fun t ↦ u (Function.update x j t)

/-- The partial derivative `∂ⱼu(x)` (the derivative of `u` along the `j`-th axis). -/
noncomputable def partialD {n : ℕ} (j : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (line u x j) (x j)

/-- `u` is a solution of `Δu = f` in Schauder's sense with exponent `p`: continuous on the closed
cube, zero on its boundary; first partial derivatives exist in the open cube and are absolutely
continuous on compact subintervals of almost every line parallel to an axis (inside the open cube,
where they are defined); second partial derivatives exist almost
everywhere, lie in `Lᵖ`, and `∑ᵢ ∂ᵢ∂ᵢu = f` almost everywhere. -/
def IsSchauderSolution (n : ℕ) (p : ℝ) (f u : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn u (cube n) ∧ (∀ x ∈ cube n \ openCube n, u x = 0) ∧
  (∀ j, ∀ x ∈ openCube n, DifferentiableAt ℝ (line u x j) (x j)) ∧
  (∀ i j, ∀ᵐ x ∂volume.restrict (openCube n), ∀ a b : ℝ, -1 / 2 < a → b < 1 / 2 →
    AbsolutelyContinuousOnInterval (line (partialD j u) x i) a b) ∧
  (∀ i j, ∀ᵐ x ∂volume.restrict (openCube n),
    DifferentiableAt ℝ (line (partialD j u) x i) (x i)) ∧
  (∀ i j, MemLp (partialD i (partialD j u)) (ENNReal.ofReal p) (volume.restrict (cube n))) ∧
  ∀ᵐ x ∂volume.restrict (openCube n), ∑ i, partialD i (partialD i u) x = f x

/--
Does there exist for every `n` an exponent `pₙ ≥ 2` such that for every `f ∈ L^{pₙ}` of the
`n`-dimensional cube there is a solution `u` of `Δu = f` vanishing on the boundary, with first
derivatives absolutely continuous on almost every line parallel to the axes and second derivatives
in `L^{pₙ}` almost everywhere? (Schauder proved `p₂ = p₃ = 2`; Mazur observed that `p₄ = 2` fails.)

Positive: Fefferman's solution in the 2015 edition works for every `p > n`. Our requirement of first
derivatives at every point of the open cube is stronger than the problem's and is part of
Fefferman's theorem. That the second derivatives lie in `Lᵖ` is asked by the problem but is not
listed in the statement of Fefferman's theorem in the commentary (it is standard Calderón–Zygmund
theory; flagged for review). The dimension is positive: for `n = 0` the cube is one point of mass
`1` and the empty sum `0` would force `f = 0`.
-/
@[category research solved, question, AMS 35]
theorem scottish_book_15 :
    ∀ n : ℕ, 0 < n → ∃ p ≥ (2 : ℝ), ∀ f : (Fin n → ℝ) → ℝ,
      MemLp f (ENNReal.ofReal p) (volume.restrict (cube n)) → ∃ u, IsSchauderSolution n p f u := by
  sorry

end ScottishBook15
