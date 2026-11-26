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
# Scottish Book Problem 180 (J. Kampé de Fériet)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 180
  (May 16, 1939), p. 271; no commentary.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 180
  (written in French in the original manuscript),
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook180

open MeasureTheory ProbabilityTheory

/-- The uniform probability on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Icc 0 1)

/--
Let `v(t, E)` be a stationary random function (mean `0`, constant second moment, covariance
depending only on `h`). Does there exist a random variable `α`, uniformly distributed on `[0, 1]`,
with `E = φ(α)`, such that `v(t₁, φ(α))` and `v(t₂, φ(α))` are independent for every `t₁ ≠ t₂`?

We read the question as: is there a random function `v(t, ·)` on the probability space `[0, 1]`
(variable `α`) with mean `0` and constant positive second moment, whose values at any two distinct
times are independent (then the covariance is `0` for `h ≠ 0`, so `v` is stationary; a covariance
that does not vanish for some `h ≠ 0` rules out independence at once)? Negative, by the standard
argument: the `v(t, ·)` would form an uncountable orthogonal family of equal positive norm in the
separable space `L²[0, 1]`. The 2015 edition has no commentary. The case of second moment `0` is
excluded: `v = 0` would then be an example. The requirement that everything lives on `[0, 1]` is
essential: on an uncountable product of probability spaces such a family exists (not
formalized here).
-/
@[category research solved, question, AMS 60]
theorem scottish_book_180 :
    ¬ ∃ v : ℝ → ℝ → ℝ, (∀ t, MemLp (v t) 2 unif) ∧ (∀ t, ∫ a, v t a ∂unif = 0) ∧
      (∃ c > 0, ∀ t, ∫ a, v t a ^ 2 ∂unif = c) ∧
      ∀ t₁ t₂, t₁ ≠ t₂ → IndepFun (v t₁) (v t₂) unif := by
  sorry

/-- Variant without mean `0` and constant second moment: no family indexed by `ℝ` of pairwise
independent square-integrable functions of positive variance on `[0, 1]` (the proof in `Funktor/`
covers any uncountable index set). -/
@[category research solved, AMS 60]
theorem scottish_book_180.variants.positive_variance :
    ¬ ∃ v : ℝ → ℝ → ℝ, (∀ t, MemLp (v t) 2 unif) ∧ (∀ t, 0 < Var[v t; unif]) ∧
      ∀ t₁ t₂, t₁ ≠ t₂ → IndepFun (v t₁) (v t₂) unif := by
  sorry

/-- Variant without moments, closest to independence of functions in the sense of Steinhaus: no
family indexed by `ℝ` of pairwise independent measurable functions on `[0, 1]`, none of them almost
everywhere constant (the proof in `Funktor/` covers any uncountable index set). -/
@[category research solved, AMS 60]
theorem scottish_book_180.variants.no_moments :
    ¬ ∃ v : ℝ → ℝ → ℝ, (∀ t, AEMeasurable (v t) unif) ∧
      (∀ t, ¬ ∃ c : ℝ, v t =ᵐ[unif] fun _ ↦ c) ∧
      ∀ t₁ t₂, t₁ ≠ t₂ → IndepFun (v t₁) (v t₂) unif := by
  sorry

end ScottishBook180
