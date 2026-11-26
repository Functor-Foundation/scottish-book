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
# Scottish Book Problem 167 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 167.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 167,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook167

/-- The Hilbert space $\ell^2$ of square-summable real sequences. -/
abbrev Hilbert : Type := lp (fun _ : ℕ ↦ ℝ) 2

/--
Let $S$ denote the surface of the unit sphere in Hilbert space. Let $f_1, \dots, f_n$ be a finite
system of real-valued continuous functions defined on $S$. Let $T$ be a continuous transformation
of $S$ into part of itself. Does there exist a point $p_0$ such that
$f_\nu(T(p_0)) = f_\nu(p_0)$ for $\nu = 1, \dots, n$?

As stated the answer is negative already for $n = 1$: let $T$ be the right shift
$(x_0, x_1, \dots) \mapsto (0, x_0, x_1, \dots)$ and $f(x) = \sum_k 2^{-k} x_k^2$. Then
$f(T x) = f(x)/2$ and $f > 0$ on $S$. Proved in `Funktor/Open/P167/Main.lean`. The negative
answer is known: see the commentary of V. Klee in the second edition of the Scottish Book
(Mauldin 2015, pp. 262-263), based on V. Klee, Trans. Amer. Math. Soc. 74 (1953), and
C. Bessaga, Bull. Acad. Polon. Sci. 14 (1966).
-/
@[category research solved, question, AMS 46 54]
theorem scottish_book_167 :
    ¬ ∀ (n : ℕ) (f : Fin n → Metric.sphere (0 : Hilbert) 1 → ℝ), (∀ ν, Continuous (f ν)) →
      ∀ T : Metric.sphere (0 : Hilbert) 1 → Metric.sphere (0 : Hilbert) 1, Continuous T →
        ∃ p, ∀ ν, f ν (T p) = f ν p := by
  sorry

end ScottishBook167
