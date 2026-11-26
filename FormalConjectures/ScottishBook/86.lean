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
# Scottish Book Problem 86 (S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 86.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 165–166 (commentary).
- [Ka90] K. S. Kazarian, *On a problem of S. Banach from the Scottish Book*, Proc. Amer. Math. Soc.
  110 (1990), 881–887.
-/

@[expose] public section

namespace ScottishBook86

open MeasureTheory

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- `g` is bounded by `M` almost everywhere on `[0, 1]`. -/
def BoundedBy (M : ℝ) (g : Lp ℝ 2 μ) : Prop := ∀ᵐ x ∂μ, |g x| ≤ M

/--
Given an orthonormal sequence `(φₙ)` of measurable functions on `[0, 1]` bounded by `M`, can one
always complete it, using functions with the same bound `M`, to a complete orthonormal system?
(Banach asks to consider the case when infinitely many functions are needed.)

This is the literal reading (same bound `M`). As Banach asks, the statement assumes that the
complement is infinite-dimensional; according to the 2015 commentary, Kazarian remarks that Banach
probably knew counterexamples with a finite-dimensional complement. The answer is negative. In this
literal reading an elementary example suffices even with an infinite-dimensional complement (found
independently; we did not look for it in the literature): a bounded complete orthonormal system
of `L²[0, b)` with `1/2 < b < 1`, rescaled to the bound `1 / √b`, leaves the complement `L²[b, 1]`,
every unit vector of which has essential supremum of `|f|` at least `1 / √(1 - b) > 1 / √b`.
Kazarian's theorem [Ka90] answers the stronger reading
in which the bound may change, see `variants.kazarian`.
-/
@[category research solved, question, AMS 42 46]
theorem scottish_book_86 :
    ¬ ∀ (φ : ℕ → Lp ℝ 2 μ) (M : ℝ), Orthonormal ℝ φ → (∀ n, BoundedBy M (φ n)) →
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))ᗮ →
      ∃ (ι : Type) (ψ : ι → Lp ℝ 2 μ), (∀ i, BoundedBy M (ψ i)) ∧
        Orthonormal ℝ (Sum.elim φ ψ) ∧
        (Submodule.span ℝ (Set.range (Sum.elim φ ψ))).topologicalClosure = ⊤ := by
  sorry

/--
Kazarian's theorem [Ka90], in a weakened form: there is a uniformly bounded orthonormal sequence
with infinite-dimensional orthogonal complement that contains no non-zero bounded function. So it
cannot be completed by uniformly bounded functions, whatever the bound. ([Ka90] proves that for
every measurable `ϕ ≥ 0` with `x² / ϕ(x) → 0` as `x → ∞` and every `N ∈ {1, 2, …, ∞}` there is a
uniformly bounded orthonormal system whose complement has dimension `N` and in which every non-zero
`f` has `∫ ϕ(|f|) = ∞`; the `L^∞` form recorded here, with `N = ∞`, follows from it with
`ϕ(x) = x³` and is attributed there to Kashin and Olevskii (1985). The 2015 commentary states
explicitly only that the complement has no uniformly bounded orthonormal basis.)
-/
@[category research solved, AMS 42 46]
theorem scottish_book_86.variants.kazarian :
    ∃ (φ : ℕ → Lp ℝ 2 μ) (M : ℝ), Orthonormal ℝ φ ∧ (∀ n, BoundedBy M (φ n)) ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))ᗮ ∧
      ∀ g ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ∀ M' : ℝ, BoundedBy M' g → g = 0 := by
  sorry

end ScottishBook86
