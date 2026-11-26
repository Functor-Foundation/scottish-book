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
# Scottish Book Problem 87 (S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 87.
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), pp. 166–173, commentary
  by L. Maligranda (Problem 87 is described as the first problem on nonlinear interpolation, with a
  positive solution).
- W. Orlicz, *On a class of operations over the space of integrable functions*, Studia Math. 14
  (1954), 302–309 (the case `β = 1`, `α = ∞`), extended to `β ≥ 1` by G. G. Lorentz and
  T. Shimogaki (as cited in the commentary).
-/

@[expose] public section

namespace ScottishBook87

open MeasureTheory

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/--
Let `y = U(x)` be a continuous operation satisfying a Lipschitz condition, defined in `L^β` (`β ≥ 1`)
with values in `L^β`. Assume that for some `α > β` there is `M_α` with: `x ∈ L^α` implies
`U(x) ∈ L^α` and `‖U(x)‖_α ≤ M_α ‖x‖_α`. Show that for every `γ` with `β < γ < α` there is `M_γ` with
the same property. (True for linear `U` by M. Riesz; Banach showed it for `α = ∞`.)

Positive. The commentary by L. Maligranda answers it through the K-method of interpolation (its
Theorem 2, credited there to Lions, Peetre and Maligranda, with the identification of the real
interpolation spaces between `L^β` and `L^α`); for `α = ∞` it gives Orlicz's theorem (`β = 1`) and
the extension by Lorentz and Shimogaki (`β ≥ 1`).

Functions on `[0, 1]` with Lebesgue measure; the Lipschitz condition is in the `L^β` norm.
Continuity is not assumed separately, since it follows from the Lipschitz condition. The relation sign after
`β` is lost in our copy of the 2015 edition and reads `β > 1` in the OCR of LA-6832; the
commentary works with `1 ≤ β < γ < α ≤ ∞`, and we state the wider range `1 ≤ β`, which contains
both readings. The commentary's second question (Problem M: is `U` then also Lipschitz in `L^γ`
when it is Lipschitz in both `L^β` and `L^α`) is the variant `scottish_book_87.variants.lipschitz`.
Not stated here: the question of Lions on the complex method (answered negatively by Cwikel).
-/
@[category research solved, AMS 46 47]
theorem scottish_book_87 (β α : ENNReal) (hβ : 1 ≤ β) (hβα : β < α) (U : (ℝ → ℝ) → (ℝ → ℝ))
    (hUβ : ∀ x, MemLp x β μ → MemLp (U x) β μ) (L : NNReal)
    (hLip : ∀ x y, MemLp x β μ → MemLp y β μ →
      eLpNorm (U x - U y) β μ ≤ L * eLpNorm (x - y) β μ)
    (Mα : NNReal) (hα : ∀ x, MemLp x α μ → MemLp (U x) α μ ∧ eLpNorm (U x) α μ ≤ Mα * eLpNorm x α μ)
    (γ : ENNReal) (hβγ : β < γ) (hγα : γ < α) :
    ∃ Mγ : NNReal, ∀ x, MemLp x γ μ → MemLp (U x) γ μ ∧ eLpNorm (U x) γ μ ≤ Mγ * eLpNorm x γ μ := by
  sorry

/--
Problem M from the commentary by L. Maligranda (Mauldin, 2nd ed., p. 168; first considered in
Maligranda's 1978 Poznań abstract on the Riesz-Thorin theorem for Lipschitz operators): is `L^γ` a
Lipschitz interpolation space between `L^β` and `L^α`, `1 ≤ β < γ < α ≤ ∞`? That is, is there a
constant `C`, depending only on `β`, `γ` and `α`, such that every operator `U` that maps `L^β` into
`L^β` and `L^α` into `L^α` and satisfies `‖U x - U y‖_β ≤ M₀ ‖x - y‖_β` on `L^β` and
`‖U x - U y‖_α ≤ M₁ ‖x - y‖_α` on `L^α` maps `L^γ` into `L^γ` with
`‖U x - U y‖_γ ≤ C max(M₀, M₁) ‖x - y‖_γ`?

Positive. The commentary derives it from its Theorem 3 (pp. 171–172, from Maligranda's 1979
thesis) by Orlicz's method: shift by an element of `L^α`, apply its Theorem 2 (K-method) in the
K-norm, use the density of `L^α`, and identify the K-space with `L^γ` (equivalent norms give `C`).

Functions on `[0, 1]` with Lebesgue measure; the Lipschitz condition in `L^β` makes `U` respect
a.e. equality, so acting on functions is the same as acting on classes. The commentary asks for
`C > 0`; enlarging `C` keeps the inequality, so we ask for `C ≥ 0`. As `L^γ ⊆ L^β`, no extension.
-/
@[category research solved, AMS 46 47]
theorem scottish_book_87.variants.lipschitz (β α γ : ENNReal) (hβ : 1 ≤ β) (hβγ : β < γ)
    (hγα : γ < α) :
    ∃ C : NNReal, ∀ (U : (ℝ → ℝ) → (ℝ → ℝ)) (M₀ M₁ : NNReal),
      (∀ x, MemLp x β μ → MemLp (U x) β μ) →
      (∀ x y, MemLp x β μ → MemLp y β μ →
        eLpNorm (U x - U y) β μ ≤ M₀ * eLpNorm (x - y) β μ) →
      (∀ x, MemLp x α μ → MemLp (U x) α μ) →
      (∀ x y, MemLp x α μ → MemLp y α μ →
        eLpNorm (U x - U y) α μ ≤ M₁ * eLpNorm (x - y) α μ) →
      ∀ x y, MemLp x γ μ → MemLp y γ μ →
        MemLp (U x) γ μ ∧ eLpNorm (U x - U y) γ μ ≤ C * max M₀ M₁ * eLpNorm (x - y) γ μ := by
  sorry

end ScottishBook87
