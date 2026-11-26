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
# Scottish Book Problem 188.1 (Eidelheit)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 188.1.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 188.1,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook188_1

/--
Let $z(x, y)$ be a function absolutely continuous on every straight line parallel to the axes of
the coordinate system, in the square $0 \le x, y \le 1$; let $f(t)$ and $g(t)$ be two absolutely
continuous functions in $0 \le t \le 1$ with values also in $[0, 1]$. Is the function
$t \mapsto z(f(t), g(t))$ also absolutely continuous?

The answer to this first question is negative: $z(x, y) = 2xy / (x^2 + y^2)$ (with $z(0, 0) = 0$)
is smooth on every line parallel to an axis, but $z(t, t)$ equals $1$ for $t \ne 0$ and $0$ at
$t = 0$. Proved in `Funktor/Open/P188_1/Main.lean`.

The entry continues: "If not, then perhaps under the additional assumptions that
$\iint |z_x|^p \, dx \, dy < \infty$, $\iint |z_y|^p \, dx \, dy < \infty$, where $p > 1$."
This second question is not formalised here.
-/
@[category research solved, question, AMS 26]
theorem scottish_book_188_1 :
    ¬ ∀ z : ℝ → ℝ → ℝ,
      (∀ c ∈ Set.Icc (0 : ℝ) 1, AbsolutelyContinuousOnInterval (fun y ↦ z c y) 0 1) →
      (∀ c ∈ Set.Icc (0 : ℝ) 1, AbsolutelyContinuousOnInterval (fun x ↦ z x c) 0 1) →
      ∀ f g : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 →
        AbsolutelyContinuousOnInterval g 0 1 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1 ∧ g t ∈ Set.Icc (0 : ℝ) 1) →
        AbsolutelyContinuousOnInterval (fun t ↦ z (f t) (g t)) 0 1 := by
  sorry

end ScottishBook188_1
