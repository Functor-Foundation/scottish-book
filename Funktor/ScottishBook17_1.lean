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
import FormalConjectures.ScottishBook.«17_1»
import FormalConjecturesForMathlib.Analysis.Calculus.IteratedDeriv.Rolle
import FormalConjecturesForMathlib.Analysis.SpecialFunctions.SmoothNowhereAnalytic

/-!
# Scottish Book Problem 17.1: proof of the negative answer

The idea is Zahorski's, as he described it (Domoradzki, Stawiska, Zarichnyi, arXiv:2603.27867,
§2.1): a smooth function whose Taylor series has radius `0` at every point agrees with no analytic
function on a perfect set. Instead of Zahorski's general construction we use an explicit lacunary
cosine series; the details are ours. The general pieces are in the library:

* `Real.exists_contDiff_forall_lt_abs_iteratedDeriv`: a smooth `F` (a lacunary cosine series)
  whose derivatives beat every Cauchy bound `C n! / ρⁿ` at every point;
* `AnalyticAt.exists_norm_iteratedDeriv_le`: the Cauchy bound for an analytic function;
* `ContDiffOn.iteratedDeriv_eq_zero_of_frequently_eq_zero` (iterated Rolle): if `F = ψ` on a
  perfect set `C ∋ x`, the zeros of `F - ψ` accumulate at `x`, so every derivative of `F - ψ`
  vanishes at `x`, and the derivatives of `F` at `x` obey the Cauchy bound of `ψ`: a contradiction.
-/

open Set Filter Topology
open scoped ContDiff

namespace Funktor.ScottishBook17_1

/-- Zahorski's form: the set where `F = φ` has no accumulation point at which `φ` is analytic. -/
theorem scottish_book_17_1.variants.isolated :
    type_of% _root_.ScottishBook17_1.scottish_book_17_1.variants.isolated := by
  obtain ⟨F, hF, hlarge⟩ := Real.exists_contDiff_forall_lt_abs_iteratedDeriv
  refine ⟨F, hF, fun ψ x hψx hacc ↦ ?_⟩
  -- `F - ψ` is smooth on the open set where `ψ` is analytic
  have hgU : ContDiffOn ℝ ∞ (F - ψ) {y | AnalyticAt ℝ ψ y} :=
    hF.contDiffOn.sub fun y hy ↦ (hy : AnalyticAt ℝ ψ y).contDiffAt.contDiffWithinAt
  have hz : ∃ᶠ y in 𝓝[≠] x, (F - ψ) y = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun y hy ↦ sub_eq_zero.mpr hy
  obtain ⟨K, ρ, hK, hρ, hρ1, hbound⟩ := hψx.exists_norm_iteratedDeriv_le
  obtain ⟨n, hn⟩ := hlarge x K ρ hK hρ hρ1
  have hzero := hgU.iteratedDeriv_eq_zero_of_frequently_eq_zero (isOpen_analyticAt ℝ ψ) hψx hz
    (m := n) (by exact_mod_cast le_top)
  rw [iteratedDeriv_sub (hF.contDiffAt.of_le (by exact_mod_cast le_top)) hψx.contDiffAt,
    sub_eq_zero] at hzero
  rw [hzero, ← Real.norm_eq_abs] at hn
  exact (hbound n).not_gt hn

example : type_of% scottish_book_17_1.variants.isolated =
    type_of% _root_.ScottishBook17_1.scottish_book_17_1.variants.isolated := rfl

/-- The stronger reading: `ψ` analytic only at the points of `C`. -/
theorem scottish_book_17_1.variants.local :
    type_of% _root_.ScottishBook17_1.scottish_book_17_1.variants.local := by
  intro h
  obtain ⟨F, hF, hiso⟩ := scottish_book_17_1.variants.isolated
  obtain ⟨C, -, hCp, ⟨x, hx⟩, ψ, hψ, hFψ⟩ := h F hF.continuous.continuousOn
  exact hiso ψ x (hψ x hx) ((hCp.2 x hx).mono (le_principal_iff.mpr hFψ))

example : type_of% scottish_book_17_1.variants.local =
    type_of% _root_.ScottishBook17_1.scottish_book_17_1.variants.local := rfl

/-- Scottish Book Problem 17.1: negative answer. -/
theorem scottish_book_17_1 : type_of% _root_.ScottishBook17_1.scottish_book_17_1 := fun h ↦
  scottish_book_17_1.variants.local fun f hf ↦
    let ⟨C, hCI, hCp, hCn, ψ, hψ, hFψ⟩ := h f hf
    ⟨C, hCI, hCp, hCn, ψ, hψ.mono hCI, hFψ⟩

example : type_of% scottish_book_17_1 = type_of% _root_.ScottishBook17_1.scottish_book_17_1 := rfl

end Funktor.ScottishBook17_1
