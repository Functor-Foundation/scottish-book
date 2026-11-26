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
# Scottish Book Problem 41 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 41.
- [Gr58] B. Grünbaum, *On a problem of S. Mazur*, Bull. Res. Council Israel Sect. F 7 (1958),
  133–135.
- [Be58] C. Bessaga, *A note on universal Banach spaces of a finite dimension*, Bull. Acad. Polon.
  Sci. Sér. Sci. Math. Astronom. Phys. 6 (1958), 97–101 (pages as in zbMATH, Zbl 0080.31104; the
  2015 edition prints 249–250).
- [So19] M. A. Sofi, *Embeddability, representability and universality involving Banach spaces*,
  [arXiv:1907.07369](https://arxiv.org/abs/1907.07369).
-/

@[expose] public section

namespace ScottishBook41

/-- `E` contains an isometric copy of every `2`-dimensional real normed space. -/
def IsUniversalForPlanes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F], Module.finrank ℝ F = 2 →
    Nonempty (F →ₗᵢ[ℝ] E)

/--
Is there a `3`-dimensional Banach space containing isometric copies of all `2`-dimensional
Banach spaces? More generally, for `k ≥ 2` (the relation sign is not legible in our copies; the
OCR of LA-6832 reads `k > 2`) is there a finite-dimensional space universal for the
`k`-dimensional ones, and what is the least dimension?

Answered negatively for dimension `3` by Grünbaum [Gr58] and for every finite dimension by Bessaga
[Be58] (V. Klee's commentary in the 2015 edition; see also [So19]): no finite-dimensional space is
isometrically universal for the `2`-dimensional spaces (`variants.finite_dimensional`). Hence the
general question also has a negative answer for every `k ≥ 2`, and the least dimension does not
exist (`variants.k_dimensional`). Proofs of all three statements are in
`Funktor/ScottishBook41.lean` (for the `3`-dimensional case a three-parameter family of octagons
that is separated in the Banach–Mazur sense, against the two-parameter family of planes of a
`3`-dimensional space).
-/
@[category research solved, question, AMS 46 52]
theorem scottish_book_41 :
    ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Module.finrank ℝ E = 3 ∧ IsUniversalForPlanes E := by
  sorry

/-- No finite-dimensional real normed space is universal for the planes [Be58]. -/
@[category research solved, AMS 46 52]
theorem scottish_book_41.variants.finite_dimensional :
    ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      FiniteDimensional ℝ E ∧ IsUniversalForPlanes E := by
  sorry

/-- The general part of the question: for every `k ≥ 2` no finite-dimensional real normed space
contains isometric copies of all `k`-dimensional ones, so the least dimension asked for does not
exist. This follows from `variants.finite_dimensional` by embedding each plane `F` into
`F × ℝ ^ (k - 2)` with the max norm. -/
@[category research solved, AMS 46 52]
theorem scottish_book_41.variants.k_dimensional (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E), FiniteDimensional ℝ E ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F], Module.finrank ℝ F = k →
        Nonempty (F →ₗᵢ[ℝ] E) := by
  sorry

end ScottishBook41
