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
# Scottish Book Problem 124 (J. Marcinkiewicz)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 124.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 219–220 (the problem;
  second-edition commentary by Z. Buczolich and M. Laczkovich on p. 220).
- [Ti26] E. C. Titchmarsh, *The zeros of certain integral functions*, Proc. London Math. Soc. (2)
  25 (1926), 283–302, Theorem VII.
-/

@[expose] public section

namespace ScottishBook124

open MeasureTheory intervalIntegral

/--
Marcinkiewicz asks what can be said about uniqueness for the integral equation
`∫₀ˣ y(t) f(x - t) dt = 0` for `0 ≤ x ≤ 1`, and conjectures: if `f` is continuous and `f(0) ≠ 0`,
then `y = 0` is the only solution.

The conjecture is true; it follows from Titchmarsh's convolution theorem [Ti26], which predates
the problem. We take `y` integrable on `[0, 1]` and `f` continuous on `[0, 1]`; the conclusion is
`y = 0` almost everywhere on `[0, 1]`. We require the equation for `0 < x < 1`; this is
equivalent, since the left side is continuous in `x` and vanishes at `x = 0`. Both editions print
the upper limit of the integral as `1` (2nd ed., p. 219); the Volterra form `∫₀ˣ` is forced by
Marcinkiewicz's own remarks (with upper limit `1`, `f ≡ 1` would be a counterexample to his
statement about `f` of bounded variation).
-/
@[category research solved, AMS 44 45]
theorem scottish_book_124 (f y : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (hf0 : f 0 ≠ 0)
    (hy : IntegrableOn y (Set.Icc 0 1))
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, y t * f (x - t) = 0) :
    y =ᵐ[volume.restrict (Set.Icc 0 1)] 0 := by
  sorry

end ScottishBook124
