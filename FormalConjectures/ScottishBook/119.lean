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
# Scottish Book Problem 119 (Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 119 and its
  commentary (J. Diestel).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 119.
- [Ol75] A. M. Olevskii, *Fourier series with respect to general orthogonal systems*, Springer
  (1975).
-/

@[expose] public section

open Set Filter

namespace ScottishBook119

/--
Is there an orthogonal system of uniformly bounded functions with the property of the Haar system:
the expansion of every continuous function in it converges uniformly?

No for systems of continuous functions: Olevskii [Ol75] showed that `C[0, 1]` has no orthonormal,
uniformly bounded Schauder basis (1981 commentary of Diestel). The original allows discontinuous
functions (the Haar system is discontinuous and not uniformly bounded); we state the version covered
by the source, with continuous orthonormal functions on `[0, 1]` and expansions converging uniformly
to the function.
-/
@[category research solved, question, AMS 42 46]
theorem scottish_book_119 :
    ¬ ∃ (φ : ℕ → ℝ → ℝ) (M : ℝ), (∀ n, ContinuousOn (φ n) (Icc 0 1)) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |φ n x| ≤ M) ∧
      (∀ n m, ∫ x in (0 : ℝ)..1, φ n x * φ m x = if n = m then 1 else 0) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
        TendstoUniformlyOn (fun N x ↦ ∑ k ∈ Finset.range N,
          (∫ y in (0 : ℝ)..1, f y * φ k y) * φ k x) f atTop (Icc 0 1) := by
  sorry

end ScottishBook119
