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
# Scottish Book Problem 106 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 106.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 106 and its
  addendum.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Filter Topology

namespace ScottishBook106

/--
A series `∑ xᵢ` in a Banach space has sum `y₀` under one ordering of its terms and `y₁` under
another. Is every point `t y₀ + (1 - t) y₁` the sum under some ordering?

Answered negatively. Marcinkiewicz's addendum (Mauldin 2015, p. 190) claims a counterexample in `L²`
and in `C`; the commentary of Mauldin and Beyer notes that it does not quite work as written and
gives Israel Halperin's corrected example in `L²` (p. 191; `C` follows since `L²` embeds into `C`).
Kornilov reconstructed Marcinkiewicz's argument, and V. M. Kadec (1986) showed that the property
fails in every infinite-dimensional Banach space (second-edition commentary, p. 192). Only the
weakest form, some real Banach space fails, is stated here. In finite dimensions the answer is
positive (Lévy–Steinitz theorem), see `variants.finite_dimensional`.
-/
@[category research solved, question, AMS 40 46]
theorem scottish_book_106 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : ℕ → E)
      (σ τ : Equiv.Perm ℕ) (y₀ y₁ : E),
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x (σ i)) atTop (𝓝 y₀) →
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x (τ i)) atTop (𝓝 y₁) →
      ∀ t : ℝ, ∃ π : Equiv.Perm ℕ,
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x (π i)) atTop (𝓝 (t • y₀ + (1 - t) • y₁)) := by
  sorry

/-- In finite-dimensional spaces the set of sums of rearrangements is an affine subspace
(Lévy–Steinitz), so the answer is positive. -/
@[category research solved, AMS 40 46]
theorem scottish_book_106.variants.finite_dimensional (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x : ℕ → E) (σ τ : Equiv.Perm ℕ) (y₀ y₁ : E)
    (h₀ : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x (σ i)) atTop (𝓝 y₀))
    (h₁ : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x (τ i)) atTop (𝓝 y₁)) (t : ℝ) :
    ∃ π : Equiv.Perm ℕ,
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x (π i)) atTop (𝓝 (t • y₀ + (1 - t) • y₁)) := by
  sorry

end ScottishBook106
