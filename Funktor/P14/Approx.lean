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
import Funktor.P14.Polynomial
import FormalConjecturesForMathlib.Analysis.SpecialFunctions.LandauKernelContDiff

/-!
# Scottish Book Problem 14: polynomials approximate a smooth compactly supported function in `Cʳ`

The general statement, with iterated Fréchet derivatives, is the library theorem
`MvPolynomial.exists_norm_iteratedFDeriv_eval_sub_le` (convolution with Landau kernels); here it
is restated for the partial derivatives `ScottishBook14.partialDeriv` of the entry.
-/

open Set Metric
open scoped ContDiff

namespace Funktor.ScottishBook14

variable {n : ℕ}

/-- **Polynomials approximate a smooth compactly supported function in `Cʳ` on a ball.** -/
theorem exists_mvPolynomial_approx {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (R₀ : ℝ) (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K : MvPolynomial (Fin n) ℝ, ∀ k ≤ r, ∀ m : Fin k → Fin n, ∀ z ∈ closedBall (0 : Fin n → ℝ) R₀,
      |ScottishBook14.partialDeriv m (fun z ↦ MvPolynomial.eval z K) z -
        ScottishBook14.partialDeriv m φ z| ≤ η := by
  obtain ⟨K, hK⟩ := MvPolynomial.exists_norm_iteratedFDeriv_eval_sub_le hφ hφc R₀ r hη
  refine ⟨K, fun k hk m z hz ↦ ?_⟩
  have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [ScottishBook14.partialDeriv, ScottishBook14.partialDeriv,
    (contDiff_eval K).iteratedLineDeriv_eq hle, hφ.iteratedLineDeriv_eq hle,
    ← sub_apply, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa [Pi.norm_single] using hK k hk z hz

end Funktor.ScottishBook14
