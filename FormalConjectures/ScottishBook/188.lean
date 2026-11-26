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
# Scottish Book Problem 188 (Sobolev)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 188, pp. 275–276
  (no commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 188,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).

*Status.* We have not established the status of this problem. The research batches 1–10 of this
project (Mauldin 1981 and 2015, Ulam 1960, zbMATH, arXiv, full-text search) found no commentary or
later reference to the entry; the 2015 edition prints it without commentary. The label
`research open` below records only that no solution is known to us, not that the question is open in
the literature. An independent review (2026-11-16) points out that the second branch is expected to
follow from the modern local theory: differentiating the equation gives a quasilinear hyperbolic system
for `(u, ∇u)`, and the local theory of such systems (Kato 1975; Hughes, Kato and Marsden, Arch. Rational
Mech. Anal. 63 (1977); cf. M. E. Taylor's treatment of fully nonlinear equations) needs `φ₀ ∈ H^s`
with `s > m/2 + 2`, below Sobolev's count `[n/2] + 3`. We have not checked these sources against the
exact statement below, so the label stays `research open`; the expected answer is positive.

*The entry* (April 20, 1940). For the Cauchy problem `u = φ₀`, `∂u/∂xₙ = φ₁` on `xₙ = 0`, existence is
known for a quasilinear hyperbolic equation `∑ Aᵢⱼ ∂²u/∂xᵢ∂xⱼ = F` (the coefficients depending on
`x, u, ∇u`) when `φ₀` has square integrable derivatives up to order `[n/2] + 3` and `φ₁` up to order
`[n/2] + 2`. For a general nonlinear equation `Φ(x, u, ∇u, ∇²u) = 0` existence is easy when the data
have one more square integrable derivative. Sobolev asks either for an equation and Cauchy data with
one derivative less (the quasilinear count) for which there is no solution, or for a proof of
existence with the quasilinear count. The entry is an alternative; we formalise the second branch as
a yes/no statement: a proof of `scottish_book_188` takes the second branch, a proof of its negation
the first.

*Reading (modelling choices; the entry does not spell out the conditions).*
- `n = m + 1` variables, `xₙ` (index `Fin.last m`) is the time variable, the data live on the
  hyperplane `xₙ = 0`, identified with `ℝᵐ`.
- `Φ` is `C^∞` in all its arguments (the entry does not specify; it asks for an example of an
  equation, and smooth `Φ` is the natural class for both branches).
- Hyperbolicity: the characteristic form `Q(ξ) = ∑ᵢⱼ ∂Φ/∂pᵢⱼ ξᵢ ξⱼ` (with `pᵢⱼ` the slot of
  `∂²u/∂xᵢ∂xⱼ`) is strictly hyperbolic with respect to the conormal `eₙ` of the initial hyperplane at
  every argument: for every `ξ ≠ 0` with `ξₙ = 0` the polynomial `τ ↦ Q(ξ + τ eₙ)` has two distinct
  real roots. In addition `∂Φ/∂pₙₙ ≥ c > 0` uniformly. Without some such uniformity the question has
  a trivial negative answer that is not the one asked for: the equation may have no solution for the
  value of `∂²u/∂xₙ²` on `xₙ = 0` (e.g. `arctan pₙₙ = ∑_{i<n} pᵢᵢ` with `Δφ₀` large somewhere). With
  the bound, `Φ` is strictly increasing in `pₙₙ` and this value is determined.
  Both conditions are required at every argument (also for non-symmetric `p`), a stronger restriction
  than Sobolev's hyperbolicity along the solution: it makes the second branch easier and a
  counterexample harder. Since `charForm` only sees the symmetric part of `∂Φ/∂p`, a dependence of
  `Φ` on `pᵢⱼ - pⱼᵢ` (invisible on Hessians) neither creates nor destroys hyperbolicity. We require
  `m ≥ 1`; for `m = 0` the problem is an ordinary differential equation.
- Data: `φ₀ ∈ H^{[n/2]+3}(ℝᵐ)`, `φ₁ ∈ H^{[n/2]+2}(ℝᵐ)` (via `MeasureTheory.MemSobolevFun`, i.e.
  Mathlib's Bessel-potential Sobolev spaces; for integer order these are, mathematically, the spaces
  of `L²` functions with square integrable distributional derivatives up to that order, which is not
  formalised here). Global `H^s(ℝᵐ)` is our reading of "square integrable derivatives"; by finite
  speed of propagation it is equivalent to a local reading for this local question. Since `[n/2] + 3 > m/2 + 2`
  and `[n/2] + 2 > m/2 + 1`, these classes embed into `C²` and `C¹`; we take the continuous
  representatives, i.e. we assume `φ₀ ∈ C²` and `φ₁ ∈ C¹` as functions (otherwise the pointwise
  initial conditions could fail for a bad representative and the statement would be trivially false).
- Solution: a classical solution, `C²` on an open neighbourhood `U` of the initial hyperplane,
  satisfying the equation on `U` and the initial conditions pointwise. The conclusion is local in
  time near every point of the hyperplane, as in the classical Cauchy problem; no uniform time of
  existence is required.
These choices are ours.
-/

@[expose] public section

namespace ScottishBook188

open scoped ContDiff

variable {m : ℕ}

/-- The space of the `n = m + 1` independent variables `x₁, …, xₙ`; `xₙ` is the time variable. -/
abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-- The initial hyperplane `xₙ = 0`, with coordinates `x₁, …, xₘ`. -/
abbrev Hyperplane (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The arguments `(x, u, (pᵢ), (pᵢⱼ))` of a second-order equation `Φ(x, u, ∇u, ∇²u) = 0`. -/
abbrev Jet (m : ℕ) := Space m × ℝ × (Fin (m + 1) → ℝ) × (Fin (m + 1) → Fin (m + 1) → ℝ)

/-- The point `(y, 0)` of the initial hyperplane. -/
def embed (y : Hyperplane m) : Space m := WithLp.toLp 2 (Fin.snoc y.ofLp 0)

/-- The partial derivative `∂u/∂xᵢ`. -/
noncomputable def partialDeriv (u : Space m → ℝ) (i : Fin (m + 1)) (x : Space m) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

@[category test, AMS 35]
lemma partialDeriv_zero (i : Fin (m + 1)) : partialDeriv (0 : Space m → ℝ) i = 0 := by
  funext x; simp [partialDeriv]

/-- The second-order jet `(x, u(x), ∇u(x), ∇²u(x))` of `u` at `x`. -/
noncomputable def jet (u : Space m → ℝ) (x : Space m) : Jet m :=
  (x, u x, fun i ↦ partialDeriv u i x, fun i j ↦ partialDeriv (partialDeriv u j) i x)

/-- The coefficient `∂Φ/∂pᵢⱼ` at the argument `X`. -/
noncomputable def symbol (Φ : Jet m → ℝ) (X : Jet m) (i j : Fin (m + 1)) : ℝ :=
  fderiv ℝ Φ X (0, 0, 0, Pi.single i (Pi.single j 1))

/-- The characteristic form `Q(ξ) = ∑ᵢⱼ ∂Φ/∂pᵢⱼ ξᵢ ξⱼ` at the argument `X`. -/
noncomputable def charForm (Φ : Jet m → ℝ) (X : Jet m) (ξ : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, symbol Φ X i j * ξ i * ξ j

/-- `Φ` defines a hyperbolic equation with respect to the time variable `xₙ`: `Φ` is smooth,
`∂Φ/∂pₙₙ ≥ c > 0`, and the characteristic form is strictly hyperbolic with respect to the conormal
`eₙ` of the initial hyperplane at every argument. -/
structure IsHyperbolicEquation (Φ : Jet m → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  timelike : ∃ c > 0, ∀ X, c ≤ symbol Φ X (Fin.last m) (Fin.last m)
  strictly_hyperbolic : ∀ X, ∀ ξ : Fin (m + 1) → ℝ, ξ (Fin.last m) = 0 → ξ ≠ 0 →
    ∃ τ₁ τ₂ : ℝ, τ₁ ≠ τ₂ ∧ charForm Φ X (ξ + τ₁ • Pi.single (Fin.last m) 1) = 0 ∧
      charForm Φ X (ξ + τ₂ • Pi.single (Fin.last m) 1) = 0

/-- `u` is a classical (`C²`) solution of `Φ = 0` on the open set `U` with Cauchy data `φ₀`, `φ₁`
on the hyperplane `xₙ = 0`, which is contained in `U`. -/
def IsCauchySolution (Φ : Jet m → ℝ) (φ₀ φ₁ : Hyperplane m → ℝ) (U : Set (Space m))
    (u : Space m → ℝ) : Prop :=
  IsOpen U ∧ (∀ y, embed y ∈ U) ∧ ContDiffOn ℝ 2 u U ∧ (∀ x ∈ U, Φ (jet u x) = 0) ∧
    ∀ y, u (embed y) = φ₀ y ∧ partialDeriv u (Fin.last m) (embed y) = φ₁ y

/-- The regularity of the data in the quasilinear count: `φ₀ ∈ H^{[n/2]+3}`, `φ₁ ∈ H^{[n/2]+2}`
(`n = m + 1`), with `C²` and `C¹` representatives. -/
def QuasilinearData (m : ℕ) (φ₀ φ₁ : Hyperplane m → ℝ) : Prop :=
  MeasureTheory.MemSobolevFun (((m + 1) / 2 + 3 : ℕ) : ℝ) (fun y ↦ (φ₀ y : ℂ)) ∧
    MeasureTheory.MemSobolevFun (((m + 1) / 2 + 2 : ℕ) : ℝ) (fun y ↦ (φ₁ y : ℂ)) ∧
    ContDiff ℝ 2 φ₀ ∧ ContDiff ℝ 1 φ₁

/--
Sobolev's question, second branch: for every hyperbolic equation `Φ(x, u, ∇u, ∇²u) = 0` in
`n = m + 1 ≥ 2` variables and all Cauchy data with the quasilinear number of square integrable
derivatives (`φ₀ ∈ H^{[n/2]+3}`, `φ₁ ∈ H^{[n/2]+2}`), the Cauchy problem has a classical solution
near the initial hyperplane. A proof of the negation is the first branch: an equation and data
with that regularity for which no solution exists.

Status not established (see the module docstring); the reading and the conditions are ours.
-/
@[category research open, AMS 35]
theorem scottish_book_188 :
    ∀ m ≥ 1, ∀ Φ : Jet m → ℝ, IsHyperbolicEquation Φ →
      ∀ φ₀ φ₁ : Hyperplane m → ℝ, QuasilinearData m φ₀ φ₁ →
        ∃ U u, IsCauchySolution Φ φ₀ φ₁ U u := by
  sorry

/-- The wave operator `Φ(X) = pₙₙ - ∑_{i<n} pᵢᵢ` as a continuous linear functional on jets. -/
noncomputable def waveOp (m : ℕ) : Jet m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.2.2.2 (Fin.last m) (Fin.last m) -
        ∑ i : Fin m, X.2.2.2 i.castSucc i.castSucc
      map_add' := fun X Y ↦ by simp [Finset.sum_add_distrib]; ring
      map_smul' := fun c X ↦ by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [mul_sub, Finset.mul_sum] }

@[category test, AMS 35]
lemma waveOp_apply (X : Jet m) :
    waveOp m X = X.2.2.2 (Fin.last m) (Fin.last m) - ∑ i : Fin m, X.2.2.2 i.castSucc i.castSucc :=
  rfl

@[category test, AMS 35]
lemma symbol_waveOp (X : Jet m) (i j : Fin (m + 1)) :
    symbol (waveOp m) X i j =
      if i = j then (if i = Fin.last m then 1 else -1) else 0 := by
  rw [symbol, ContinuousLinearMap.fderiv, waveOp_apply]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
  all_goals simp [Pi.single_apply, ite_apply, Fin.castSucc_ne_last, eq_comm] <;> split_ifs <;> simp

@[category test, AMS 35]
lemma charForm_waveOp (X : Jet m) (η : Fin (m + 1) → ℝ) :
    charForm (waveOp m) X η = η (Fin.last m) ^ 2 - ∑ i : Fin m, η i.castSucc ^ 2 := by
  simp only [charForm, symbol_waveOp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_ne_last, sq]
  ring

/-- Sanity check: the wave equation `∂²u/∂xₙ² = ∑_{i<n} ∂²u/∂xᵢ²` is hyperbolic in the sense of
`IsHyperbolicEquation`, so the class of equations is nonempty. -/
@[category test, AMS 35]
theorem isHyperbolicEquation_wave : IsHyperbolicEquation (waveOp m) where
  smooth := (waveOp m).contDiff
  timelike := ⟨1, one_pos, fun X ↦ by simp [symbol_waveOp]⟩
  strictly_hyperbolic := by
    intro X ξ hξ hne
    set S := ∑ i : Fin m, ξ i.castSucc ^ 2 with hS
    have hpos : 0 < S := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
      rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
      · have hk' : ξ k.castSucc ≠ 0 := hk
        exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
          (f := fun i : Fin m ↦ ξ i.castSucc ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
      · exact absurd hξ hk
    refine ⟨Real.sqrt S, -Real.sqrt S, ?_, ?_, ?_⟩
    · have := Real.sqrt_pos.2 hpos; linarith
    all_goals
      rw [charForm_waveOp]
      simp [Fin.castSucc_ne_last, hξ, Real.sq_sqrt hpos.le, ← hS]

/-- Sanity check: zero data are admissible and the wave equation has the zero solution, so the
hypotheses and the conclusion of `scottish_book_188` can hold together. -/
@[category test, AMS 35]
theorem wave_zero_data :
    QuasilinearData m 0 0 ∧ IsCauchySolution (waveOp m) 0 0 Set.univ 0 := by
  refine ⟨⟨?_, ?_, contDiff_const, contDiff_const⟩, isOpen_univ, fun _ ↦ trivial,
    contDiffOn_const, fun x _ ↦ ?_, fun y ↦ ?_⟩
  · simp only [Pi.zero_apply, Complex.ofReal_zero]
    exact MeasureTheory.memSobolevFun_zero (Hyperplane m) ℂ _
  · simp only [Pi.zero_apply, Complex.ofReal_zero]
    exact MeasureTheory.memSobolevFun_zero (Hyperplane m) ℂ _
  · simp [waveOp_apply, jet, partialDeriv_zero]
  · simp [partialDeriv]

end ScottishBook188
