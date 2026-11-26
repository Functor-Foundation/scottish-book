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
# Scottish Book Problem 186 (S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 186.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 164–165 (commentary to
  Problem 85 by A. Olevskii) and p. 274 (remark).
- [Kr74] A. S. Krantsberg, Mat. Sb. 93(135) (1974), 540–553.
-/

@[expose] public section

namespace ScottishBook186

open MeasureTheory

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- A complete orthonormal system in `L²[0, 1]`. -/
def IsCompleteONS (φ : ℕ → Lp ℝ 2 μ) : Prop :=
  Orthonormal ℝ φ ∧ (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤

/-- The partial sums of the expansion of `f` in `φ` are unbounded at almost every point. -/
def UnboundedAE (φ : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ¬ BddAbove (Set.range fun N ↦
    |(∑ n ∈ Finset.range N, inner ℝ (φ n) f • φ n : Lp ℝ 2 μ) x|)

/--
Does there exist a complete orthonormal system `(φᵢ)` on `[0, 1]` such that for every continuous
function `f` on `[0, 1]`, not identically zero, the expansion of `f` is unbounded at almost every
point?

Positive: Krantsberg's system [Kr74] (Mauldin 2015, commentary to Problem 85 and remark to 186).
-/
@[category research solved, question, AMS 42]
theorem scottish_book_186 :
    ∃ φ : ℕ → Lp ℝ 2 μ, IsCompleteONS φ ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → (∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0) →
        ∀ hf : MemLp f 2 μ, UnboundedAE φ (hf.toLp _) := by
  sorry

end ScottishBook186
