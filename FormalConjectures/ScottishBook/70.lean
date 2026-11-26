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
# Scottish Book Problem 70 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 70.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 150 (no commentary).

Ulam asks for a proof of an approximation lemma for real polynomials
`f(x₁, …, xₙ; t₁, …, t_r)` on the unit cube `0 ≤ xᵢ ≤ 1`, `0 ≤ tⱼ ≤ 1`, where the `t`'s play the
role of parameters. Let `f₁` vanish identically at `x = 0` (for all values of the parameters) and
let `ε > 0`. Then there should be a polynomial `f₂` and constants `K, ρ > 0`, independent of `ε`
(Ulam asks whether one can even take `K = ρ = 1`), such that

  (1) `|f₁ − f₂| < ε` on the cube;
  (2) the `x`-derivatives of `f₂` at `x = 0` "imitate" `f₂`: if two parameter points `T'`, `T''`
      satisfy `|f₂(x; T') − f₂(x; T'')| < ε`, then `|∂f₂/∂xᵢ(0; T') − ∂f₂/∂xᵢ(0; T'')| < K ε`
      for every `i`;
  (3) the `x`-derivatives at `0` are "essentially different from zero": for at least one `i`
      there are parameter points `T*`, `T**` with `|∂f₂/∂xᵢ(0; T*) − ∂f₂/∂xᵢ(0; T**)| > ρ`.

The entry adds that the lemma would give an affirmative answer to Hilbert's problem on the
introduction of analytic parameters in `n`-parameter groups (Hilbert's fifth problem), solved for
compact groups by von Neumann.

**Status.** In the reading below the statement is proved, for all constants `K, ρ > 0`
(`Funktor/Open/P70/Main.lean`, in this repository; see the caveat). The status
of the lemma Ulam intended is not established. The 2015 edition has no commentary; our searches
(Mauldin 1981 and 2015, Ulam 1960, zbMATH, arXiv, the survey of Domoradzki, Stawiska and
Zarichnyi, 2026) found no later discussion of the lemma itself. Hilbert's fifth problem was
solved by Gleason and Montgomery–Zippin (1952) by other means. The category `research solved`
records that the statement as written is proved; it should not be presented as a solution of the
entry.

**Reading.** The symbols lost in the text layer of the 2015 edition were recovered from the
glyphs of the typeset formulas: the bound in (1) and the hypothesis in (2) are the same `ε`, the
conclusion of (2) is `K ε`, and the lower bound in (3) is the constant `ρ`. (The text layer of the
1977 report shows the character `6` in the hypothesis of (2); the scanned page, p. 19 of the
report, shows `ε`. In sentence (2) the 2015 edition prints "at the point `xᵢ = 1`", a misprint:
the formula below it and the 1977 report have `x = 0`.) We read the inequalities in (1)
and in the hypothesis of (2) as holding for all `x` in the cube, the constants as depending on
`f₁` (but not on `ε`), and we require `n, r ≥ 1` (for `n = 0` or `r = 0` condition (3) cannot
hold). Vanishing of `f₁(0; t)` for `t` in the cube is the same as vanishing identically, since a
polynomial vanishing on a set with nonempty interior is zero. Partial derivatives are the formal
ones (`MvPolynomial.pderiv`), which agree with the analytic ones for polynomials.

**Caveat: in this reading the lemma is elementary.** Put `f₂ = f₁ + g + q`, where
`q = ∑ᵢ xᵢ (1 − xᵢ) ^ N · aᵢ` (with `N` large) is uniformly small and sets the derivatives at
`x = 0` to `(2 ρ t₁, 0, …, 0)`, and `g` is a small polynomial front in `x₁ − η t₁` near `x = 0`
which puts parameter points with `|t₁' − t₁''| ≥ K ε / (2 ρ)` at uniform distance greater than
`ε`; then (1) and (3) are immediate, and in (2) the hypothesis fails whenever the conclusion does.
The construction uses that the threshold in the hypothesis of (2) is `ε` itself. The formal
content being elementary suggests that the reading does not capture Ulam's intent (presumably a
control coming from the structure of a group law, not from an arbitrary polynomial); we know no
other reading supported by the text.
-/

@[expose] public section

namespace ScottishBook70

open MvPolynomial

/-- The unit cube `[0, 1]^m`. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1

variable {n r : ℕ}

/-- The value `f(x; t)` of a real polynomial in the variables `x₁, …, xₙ` (`Sum.inl`) and the
parameters `t₁, …, t_r` (`Sum.inr`). -/
noncomputable def ev (f : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) (t : Fin r → ℝ) : ℝ :=
  eval (Sum.elim x t) f

/-- The partial derivative `∂f/∂xᵢ` at the point `x = 0`, for the parameter value `t`. -/
noncomputable def dxAtZero (f : MvPolynomial (Fin n ⊕ Fin r) ℝ) (i : Fin n) (t : Fin r → ℝ) : ℝ :=
  ev (pderiv (Sum.inl i) f) 0 t

/-- Conditions (1)–(3) of Ulam's lemma for the approximating polynomial `f₂`, with the constants
`K` and `ρ` and the accuracy `ε`. -/
def UlamConditions (f₁ f₂ : MvPolynomial (Fin n ⊕ Fin r) ℝ) (K ρ ε : ℝ) : Prop :=
  (∀ x ∈ unitCube n, ∀ t ∈ unitCube r, |ev f₁ x t - ev f₂ x t| < ε) ∧
  (∀ T' ∈ unitCube r, ∀ T'' ∈ unitCube r,
    (∀ x ∈ unitCube n, |ev f₂ x T' - ev f₂ x T''| < ε) →
      ∀ i, |dxAtZero f₂ i T' - dxAtZero f₂ i T''| < K * ε) ∧
  (∃ i, ∃ T' ∈ unitCube r, ∃ T'' ∈ unitCube r, ρ < |dxAtZero f₂ i T' - dxAtZero f₂ i T''|)

/--
Ulam's lemma, in the reading explained in the module docstring: for every real polynomial `f₁`
in `x₁, …, xₙ; t₁, …, t_r` (`n, r ≥ 1`) vanishing at `x = 0` for all parameters in the cube,
there are constants `K, ρ > 0` such that for every `ε > 0` some polynomial `f₂` satisfies
conditions (1)–(3).

Proved in `Funktor/Open/P70/Main.lean` (`main`); elementary in this reading, see the caveat in the
module docstring.
-/
@[category research solved, AMS 22 26 41]
theorem scottish_book_70 (hn : 0 < n) (hr : 0 < r) (f₁ : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (hf₁ : ∀ t ∈ unitCube r, ev f₁ 0 t = 0) :
    ∃ K > 0, ∃ ρ > 0, ∀ ε > 0, ∃ f₂ : MvPolynomial (Fin n ⊕ Fin r) ℝ,
      UlamConditions f₁ f₂ K ρ ε := by
  sorry

/-- Ulam's parenthetical question: can one take `K = ρ = 1`? Yes in this reading
(`Funktor/Open/P70/Main.lean`, `unit_constants`). -/
@[category research solved, AMS 22 26 41]
theorem scottish_book_70.variants.unit_constants (hn : 0 < n) (hr : 0 < r)
    (f₁ : MvPolynomial (Fin n ⊕ Fin r) ℝ) (hf₁ : ∀ t ∈ unitCube r, ev f₁ 0 t = 0) :
    ∀ ε > 0, ∃ f₂ : MvPolynomial (Fin n ⊕ Fin r) ℝ, UlamConditions f₁ f₂ 1 1 ε := by
  sorry

/-- Sanity check: the derivative at `x = 0` of `xᵢ tⱼ` with respect to `xᵢ` is `tⱼ`. -/
@[category test, AMS 26]
theorem dxAtZero_X_mul_X (i : Fin n) (j : Fin r) (t : Fin r → ℝ) :
    dxAtZero (X (Sum.inl i) * X (Sum.inr j)) i t = t j := by
  simp [dxAtZero, ev, pderiv_X]

/-- Sanity check: conditions (2) and (3) are compatible. For `n = r = 1`, `f₁ = f₂ = x t`
satisfies all three conditions with `K = 1`, `ρ = 1 / 2` and every `ε > 0`. -/
@[category test, AMS 26]
theorem ulamConditions_x_mul_t (ε : ℝ) (hε : 0 < ε) :
    UlamConditions (n := 1) (r := 1) (X (Sum.inl 0) * X (Sum.inr 0))
      (X (Sum.inl 0) * X (Sum.inr 0)) 1 (1 / 2) ε := by
  have hd : ∀ t : Fin 1 → ℝ,
      dxAtZero (n := 1) (r := 1) (X (Sum.inl 0) * X (Sum.inr 0)) 0 t = t 0 :=
    dxAtZero_X_mul_X 0 0
  have hev : ∀ (x t : Fin 1 → ℝ),
      ev (n := 1) (r := 1) (X (Sum.inl 0) * X (Sum.inr 0)) x t = x 0 * t 0 := by
    intro x t; simp [ev]
  have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ unitCube 1 := by
    simp only [unitCube, Set.mem_pi, Set.mem_univ, forall_const]; norm_num
  have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ unitCube 1 := by
    simp only [unitCube, Set.mem_pi, Set.mem_univ, forall_const]; norm_num
  refine ⟨fun x _ t _ ↦ by simpa using hε, ?_, ⟨0, _, h1, _, h0, by rw [hd, hd]; norm_num⟩⟩
  intro T' _ T'' _ h i
  have := h _ h1
  rw [hev, hev] at this
  rw [Subsingleton.elim i 0, hd, hd]
  simpa using this
