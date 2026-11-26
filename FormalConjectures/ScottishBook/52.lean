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
# Scottish Book Problem 52 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 52.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 52 and its
  addendum ("Solved by Mazurkiewicz").
- S. Mazurkiewicz, *Über die Menge der differenzierbaren Funktionen*, Fund. Math. 27 (1936),
  244–249.
-/

@[expose] public section

open Set unitInterval MeasureTheory

namespace ScottishBook52

/-- The continuous functions on `[0, 1]` that have a (finite) derivative at every point of
`[0, 1]`, one-sided at the endpoints: the constant extension `IccExtend` of `f` to `ℝ` is
differentiable within `[0, 1]` at every point of `[0, 1]`. -/
def differentiableFunctions : Set C(I, ℝ) :=
  {f | ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ (IccExtend zero_le_one f) (Icc 0 1) x}

/-- The continuous functions on `[0, 1]` that have a (finite) derivative at every interior point
of `[0, 1]`; at interior points the constant extension `IccExtend` agrees with `f` nearby. -/
def interiorDifferentiableFunctions : Set C(I, ℝ) :=
  {f | ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (IccExtend zero_le_one f) x}

/--
Show that the functions which are continuous and defined in the interval `[0, 1]` and have a
derivative everywhere do not form a Borel set in the space `C` of continuous functions. (The entry
also says that the set is not an `F_σ` and that it is the complement of an analytic set.)

Solved by Mazurkiewicz (addendum; Fund. Math. 27 (1936)). The entry writes `(0,1)` both for the
domain and for the space `C`; we read it as the closed interval, as is customary for the space `C`,
and "everywhere" as every point of `[0, 1]`, with one-sided derivatives at `0` and `1`. The
reading that asks only for derivatives at interior points is the variant `interior`.
`C(I, ℝ)` carries the topology of uniform convergence; Borel sets are those of `borel C(I, ℝ)`.
-/
@[category research solved, AMS 26 54]
theorem scottish_book_52 : ¬ MeasurableSet[borel C(I, ℝ)] differentiableFunctions := by
  sorry

/-- The same with derivatives required only at the interior points of `[0, 1]`. -/
@[category research solved, AMS 26 54]
theorem scottish_book_52.variants.interior :
    ¬ MeasurableSet[borel C(I, ℝ)] interiorDifferentiableFunctions := by
  sorry

end ScottishBook52
