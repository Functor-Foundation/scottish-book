/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«93»
import FormalConjecturesForMathlib.Analysis.BoundedVariation.LipschitzCurve
import FormalConjecturesForMathlib.Analysis.BoundedVariation.ShortestCurve

/-!
# Scottish Book Problem 93: proof (a continuous description of bounded variation exists)

If a set `R` in a finite-dimensional real normed space is the image of `[0, 1]` under a continuous
map, then `R` is compact, connected and nonempty. If it is also the image of `[0, 1]` under a map of
bounded variation `γ₂` with variation `V`, then by
`BoundedVariationOn.exists_lipschitzWith_image_Icc_eq` it is the image of `[0, 1]` under a
`C · 4V`-Lipschitz map (`C` depends only on the space), which is continuous and of bounded
variation (`exists_continuousOn_boundedVariationOn_image_Icc_eq`, both in
`FormalConjecturesForMathlib/Analysis/BoundedVariation/LipschitzCurve.lean`). This answers the first
question of the problem affirmatively, in the plane (`scottish_book_93`) and in `ℝⁿ`
(`scottish_book_93.variants.euclidean`), as Ward announced in the addendum for the plane (with the
length bound `2 H¹(R)`, which we do not prove). Our argument (ε-nets counted by the variation, walks
through the net, Lipschitz extension and Arzelà–Ascoli) is self-contained; it does not go through
Hausdorff measure or arcs, unlike the classical proofs of Gołąb and Ważewski cited in the
commentary, which use linear measure.

The second question (is the least length attained?) is answered affirmatively in `ℝⁿ`
(`scottish_book_93.variants.attained`) by `exists_continuousOn_image_Icc_eq_eVariationOn_le`
(`FormalConjecturesForMathlib/Analysis/BoundedVariation/ShortestCurve.lean`, any metric space):
constant-speed reparametrization of a minimizing sequence, Arzelà–Ascoli, lower semicontinuity of
the variation.
-/

namespace Funktor.ScottishBook93

open Set

theorem scottish_book_93 (R : Set (ℝ × ℝ))
    (h₁ : ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R)
    (h₂ : ∃ γ : ℝ → ℝ × ℝ, BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = R :=
  exists_continuousOn_boundedVariationOn_image_Icc_eq h₁ h₂

/-- The statement proved here is literally the one recorded in the repository. -/
example : type_of% scottish_book_93 = type_of% _root_.ScottishBook93.scottish_book_93 := rfl

theorem scottish_book_93.variants.euclidean (n : ℕ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R)
    (h₂ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), BoundedVariationOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = R) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) ∧
      BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R :=
  exists_continuousOn_boundedVariationOn_image_Icc_eq h₁ h₂

/-- The variant proved here is literally the one recorded in the repository. -/
example : type_of% scottish_book_93.variants.euclidean =
    type_of% _root_.ScottishBook93.scottish_book_93.variants.euclidean := rfl

theorem scottish_book_93.variants.attained (n : ℕ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (h : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) ∧
      BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R) :
    ∃ γ₀ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ₀ (Icc 0 1) ∧
      BoundedVariationOn γ₀ (Icc 0 1) ∧ γ₀ '' Icc 0 1 = R ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) → γ '' Icc 0 1 = R →
        eVariationOn γ₀ (Icc 0 1) ≤ eVariationOn γ (Icc 0 1) :=
  exists_continuousOn_image_Icc_eq_eVariationOn_le h

/-- The variant proved here is literally the one recorded in the repository. -/
example : type_of% scottish_book_93.variants.attained =
    type_of% _root_.ScottishBook93.scottish_book_93.variants.attained := rfl

end Funktor.ScottishBook93
