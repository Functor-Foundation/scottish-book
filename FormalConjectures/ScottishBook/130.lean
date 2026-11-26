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
# Scottish Book Problem 130 (Kaczmarz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 130.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 130.
- [BL17] J. Bourgain, M. Lewko, *Sidonicity and variants of Kaczmarz's problem*, Ann. Inst. Fourier
  67 (2017), arXiv:1504.05290 ("Kaczmarz's Scottish book problem (problem 130) which, in its
  original formulation, was answered negatively by Rudin").
-/

@[expose] public section

open Set MeasureTheory

namespace ScottishBook130

/-- An orthonormal system of continuous functions on `[0, 1]`, uniformly bounded by `M`. -/
def IsBoundedONS (f : ℕ → ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ n, ContinuousOn (f n) (Icc 0 1)) ∧ (∀ n, ∀ t ∈ Icc (0 : ℝ) 1, |f n t| ≤ M) ∧
    ∀ n m, ∫ t in (0 : ℝ)..1, f n t * f m t = if n = m then 1 else 0

/-- Lacunary in Kaczmarz's sense: for every `p > 2`, `‖Σ cₖ fₖ‖_p ≤ M_p (Σ cₖ²)^{1/2}`.
Meaningful only together with `IsBoundedONS`: for a non-integrable sum the interval integral is `0`
by convention, so the inequality would hold trivially. -/
def IsLacunary (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ p > (2 : ℝ), ∃ Mp, ∀ (n : ℕ) (c : ℕ → ℝ),
    (∫ t in (0 : ℝ)..1, |∑ k ∈ Finset.range n, c k * f k t| ^ p) ^ (1 / p) ≤
      Mp * (∑ k ∈ Finset.range n, c k ^ 2) ^ (1 / 2 : ℝ)

/--
Let `(fₙ)` be a uniformly bounded, orthogonal, lacunary system. Is there `γ > 0` with
`max_t |c₁f₁(t) + ⋯ + cₙfₙ(t)| ≥ γ Σ |cₖ|` for all finite sequences `c` (the Sidon property)?

No: Rudin, according to [BL17] and the second-edition commentary (Mauldin 2015, p. 223). We read
"orthogonal" as orthonormal, as in [BL17]: without normalization the answer is trivially negative
(e.g. `fₙ = cos (2π 2ⁿ t) / (n + 1)`). We state it for real-valued systems of continuous functions
on `[0, 1]` (Rudin's examples are trigonometric, built from complex exponentials), the maximum being
taken over `[0, 1]`.
-/
@[category research solved, question, AMS 42]
theorem scottish_book_130 :
    ¬ ∀ (f : ℕ → ℝ → ℝ) (M : ℝ), IsBoundedONS f M → IsLacunary f →
      ∃ γ > (0 : ℝ), ∀ (n : ℕ) (c : ℕ → ℝ), ∃ t ∈ Icc (0 : ℝ) 1,
        γ * ∑ k ∈ Finset.range n, |c k| ≤ |∑ k ∈ Finset.range n, c k * f k t| := by
  sorry

end ScottishBook130
