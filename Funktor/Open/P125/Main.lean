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
import FormalConjectures.ScottishBook.«125»

/-!
# Scottish Book Problem 125 (Infeld): the criterion fails in its literal reading

Infeld's entry asks whether, for every "decent" function `f(x, y)` for which the equations
`x f_x + y f_y = 0` and `4 f_x f_y = 1` hold along a curve `y = φ(x)`, the values of `f` on the
curve are a function of `x / φ(x)` alone (the case `f = a x + b y` excepted). In
`FormalConjectures/ScottishBook/125.lean` this is recorded literally: `f` smooth on an open set,
`φ` continuous on an open interval, the two equations imposed at the points of the curve. Since
2026-11-19 that file records the negation of the criterion; this file proves it, with an explicit
example.

**The example.** Put `σ(x) = 2 - (x - 2)²` (positive for `|x - 2| < √2`) and

  `f(x, y) = x³ / 6 - x + y / (2 σ(x))`,  `φ(x) = - x σ(x)²`,  `I = (3/4, 13/4)`.

Along the curve `y = φ(x)` we get `f_x = σ(x) / 2` and `f_y = 1 / (2 σ(x))`, so both equations of
condition A hold. Since `x / φ(x) = - 1 / σ(x)²` and `σ(1) = σ(3) = 1`, the points `x = 1` and
`x = 3` have the same value of `x / φ(x)`, namely `-1`; but `f(1, φ(1)) = -4/3` and
`f(3, φ(3)) = 0`. Hence no function `F` with `F(x / φ(x)) = f(x, φ(x))` exists. The function `f`
is not of the form `a x + b y`.

How the example was found: writing `f(x, y) = h(x) + (y - φ(x)) k(x)`, condition A along the curve
`φ(x) = - x σ(x)²` forces `k = 1 / (2 σ)` and `h' = - x σ'`, so `h(x₂) - h(x₁) = ∫ (σ - σ₀)` between
two points with `σ(x₁) = σ(x₂) = σ₀`, which is nonzero for a suitable such pair as soon as `σ`
is not monotone.

This is a remark on the wording of the entry, not a solution of a research problem: the literal
reading is either trivial (when `x / φ(x)` is one-to-one) or false, so it most likely misses
Infeld's intent. We know of no literature on the entry.

* `conditionA_example`: condition A holds for the example.
* `no_F`: no `F` exists for the example.
* `main`: the statement `scottish_book_125` (the negation of the criterion).
-/

namespace Funktor.Open.P125

open ScottishBook125
open scoped ContDiff

/-- The auxiliary function `σ(x) = 2 - (x - 2)²`. -/
noncomputable def σ (x : ℝ) : ℝ := 2 - (x - 2) ^ 2

/-- The example: `f(x, y) = x³ / 6 - x + y / (2 σ(x))`. -/
noncomputable def f (p : ℝ × ℝ) : ℝ := p.1 ^ 3 / 6 - p.1 + p.2 / (2 * σ p.1)

/-- The curve: `φ(x) = - x σ(x)²`. -/
noncomputable def φ (x : ℝ) : ℝ := -(x * σ x ^ 2)

/-- The domain of `f`: the strip where `σ` is positive. -/
def U : Set (ℝ × ℝ) := {p | 0 < σ p.1}

/-- The interval of the parameter. -/
def I : Set ℝ := Set.Ioo (3 / 4) (13 / 4)

lemma continuous_σ : Continuous σ := by unfold σ; fun_prop

lemma contDiff_σ : ContDiff ℝ ∞ σ := by unfold σ; fun_prop

lemma σ_pos_of_mem {x : ℝ} (hx : x ∈ I) : 0 < σ x := by
  obtain ⟨h1, h2⟩ := hx
  unfold σ
  nlinarith

lemma isOpen_U : IsOpen U :=
  isOpen_lt continuous_const (continuous_σ.comp continuous_fst)

lemma contDiffOn_f : ContDiffOn ℝ ∞ f U := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 3 / 6 - p.1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * σ p.1) :=
    contDiff_const.mul (contDiff_σ.comp contDiff_fst)
  exact h1.contDiffOn.add (h2.contDiffOn.div h3.contDiffOn fun p hp ↦ by
    have : 0 < σ p.1 := hp
    positivity)

lemma differentiableAt_f {p : ℝ × ℝ} (hp : 0 < σ p.1) : DifferentiableAt ℝ f p :=
  (contDiffOn_f.contDiffAt (isOpen_U.mem_nhds hp)).differentiableAt (by simp)

/-- The partial derivative of `f` in `x`. -/
lemma partialX_f {x y : ℝ} (hx : 0 < σ x) :
    partialX f (x, y) = x ^ 2 / 2 - 1 + y * (2 * (x - 2)) / (2 * σ x ^ 2) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h1 := (differentiableAt_f (p := (x, y)) hx).hasFDerivAt.comp_hasDerivAt x hc
  have hne : σ x ≠ 0 := hx.ne'
  have hσ : HasDerivAt σ (-(2 * (x - 2))) x := by
    have := ((((hasDerivAt_id' x).sub_const 2).pow 2).const_sub 2)
    have h : HasDerivAt (fun t : ℝ ↦ 2 - (t - 2) ^ 2)
        (-(((2 : ℕ) : ℝ) * (x - 2) ^ (2 - 1) * 1)) x := this
    exact h.congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6 - t + y / (2 * σ t))
      (x ^ 2 / 2 - 1 + y * (2 * (x - 2)) / (2 * σ x ^ 2)) x := by
    have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6 - t) (x ^ 2 / 2 - 1) x := by
      have := (((hasDerivAt_id' x).pow 3).div_const 6).sub (hasDerivAt_id' x)
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6 - t)
          (((3 : ℕ) : ℝ) * x ^ (3 - 1) * 1 / 6 - 1) x := this
      exact h.congr_deriv (by norm_num; ring)
    have hb : HasDerivAt (fun t : ℝ ↦ y / (2 * σ t))
        (y * (2 * (x - 2)) / (2 * σ x ^ 2)) x := by
      have := (hasDerivAt_const x y).div (hσ.const_mul 2) (by simpa using hne)
      have h : HasDerivAt (fun t : ℝ ↦ y / (2 * σ t))
          ((0 * (2 * σ x) - y * (2 * -(2 * (x - 2)))) / (2 * σ x) ^ 2) x := this
      exact h.congr_deriv (by field_simp; ring)
    exact ha.add hb
  exact h1.unique h2

/-- The partial derivative of `f` in `y`. -/
lemma partialY_f {x y : ℝ} (hx : 0 < σ x) : partialY f (x, y) = 1 / (2 * σ x) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h1 := (differentiableAt_f (p := (x, y)) hx).hasFDerivAt.comp_hasDerivAt y hc
  have h2 : HasDerivAt (fun t : ℝ ↦ x ^ 3 / 6 - x + t / (2 * σ x)) (1 / (2 * σ x)) y := by
    exact ((hasDerivAt_id' y).div_const (2 * σ x)).const_add (x ^ 3 / 6 - x)
  exact h1.unique h2

/-- Condition A holds for the example along the whole curve. -/
theorem conditionA_example : ConditionA f φ I := by
  intro x hx
  have hσ := σ_pos_of_mem hx
  rw [partialX_f hσ, partialY_f hσ]
  have hne : σ x ≠ 0 := hσ.ne'
  have e1 : x ^ 2 / 2 - 1 + φ x * (2 * (x - 2)) / (2 * σ x ^ 2) = σ x / 2 := by
    unfold φ
    field_simp
    unfold σ
    ring
  rw [e1]
  constructor
  · unfold φ
    field_simp
    ring
  · field_simp
    norm_num

/-- The example is not of the excluded form `a x + b y`. -/
theorem not_linear : ¬ ∃ a b : ℝ, a * b = 1 / 4 ∧ ∀ p ∈ U, f p = a * p.1 + b * p.2 := by
  rintro ⟨a, b, -, h⟩
  have h1 := h (1, 0) (by norm_num [U, σ])
  have h3 := h (3, 0) (by norm_num [U, σ])
  norm_num [f, σ] at h1 h3
  linarith

/-- For the example, the values of `f` on the curve are not a function of `x / φ(x)`: the points
`x = 1` and `x = 3` have the same quotient `-1` and different values `-4/3` and `0`. -/
theorem no_F : ¬ ∃ F : ℝ → ℝ, ∀ x ∈ I, F (x / φ x) = f (x, φ x) := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 (by norm_num [I])
  have h3 := hF 3 (by norm_num [I])
  norm_num [f, φ, σ] at h1 h3
  linarith

/-- The statement `scottish_book_125`: Infeld's criterion in the literal reading is false
(until 2026-11-19 that file recorded the criterion itself, as an open question). -/
theorem main : type_of% @scottish_book_125 := by
  intro h
  refine no_F (h U f I φ isOpen_U contDiffOn_f not_linear isOpen_Ioo ⟨2, by norm_num [I]⟩
    (convex_Ioo _ _) ?_ (fun x hx ↦ σ_pos_of_mem hx) conditionA_example)
  have : Continuous φ := by unfold φ; exact (continuous_id.mul (continuous_σ.pow 2)).neg
  exact this.continuousOn

end Funktor.Open.P125
