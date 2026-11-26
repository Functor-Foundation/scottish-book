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
import FormalConjectures.ScottishBook.«162»
import FormalConjecturesForMathlib.Dynamics.Ergodic.NatMulPeriodic

/-!
# Scottish Book Problem 162: `f(nx)` takes both values infinitely often; Banach's theorem

Proofs for `ScottishBook162`. The general results live in the library module
`FormalConjecturesForMathlib/Dynamics/Ergodic/NatMulPeriodic.lean`.

The main theorem is two applications of `Function.Periodic.ae_frequently_natCast_mul_mem`: a
measurable `1`-periodic set of positive measure is hit by `n x` for infinitely many `n`, for almost
every `x`. Its proof is ergodicity of doubling on the circle `ℝ / ℤ`: for a set `A` of positive
measure on the circle, `A_N = {y | ∀ n ≥ N, n • y ∉ A}` satisfies `A_N ⊆ 2⁻¹ A_N` (since
`n (2 y) = (2 n) y`), so it is null or conull (`AddCircle.ergodic_nsmul`); conull is impossible
because multiplication by `N + 2` preserves measure. The hypothesis that `f` takes only the values
`±1` is not needed. `variants.limsup` follows by bounding `f(nx)` in `[-1, 1]`.

`variants.banach` (Banach's theorem from the addendum) is
`Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf`: it combines the above with the
converse `Real.ae_forall_natCast_mul_notMem` (a `1`-periodic set null on `[0, 1]` is avoided by
every `n x`, `n ≥ 1`, for almost every `x`), applied to `{f > ess sup}`, `{f < ess inf}` and to
`{f > q}`, `{f < q}` for rational `q`. `variants.banach_lebesgue` reduces the Lebesgue measurable
case to the Borel one: `f` agrees with the Borel `1`-periodic `g ∘ fract` off a `1`-periodic set
null on `[0, 1]`.
-/

open ScottishBook162

namespace Funktor.ScottishBook162

open MeasureTheory Set Filter

/-- Both values are taken on sets of positive measure, so by
`Function.Periodic.ae_frequently_natCast_mul_mem` each is hit infinitely often almost surely. -/
theorem scottish_book_162 : type_of% ScottishBook162.scottish_book_162 := by
  intro f hf hper _ hpos hneg
  exact (hper.ae_frequently_natCast_mul_mem hf (measurableSet_singleton 1) hpos).and
    (hper.ae_frequently_natCast_mul_mem hf (measurableSet_singleton (-1)) hneg)

/-- The `limsup` / `liminf` form of the question. -/
theorem scottish_book_162_limsup : type_of% ScottishBook162.scottish_book_162.variants.limsup := by
  intro f hf hper hval hpos hneg
  filter_upwards [scottish_book_162 f hf hper hval hpos hneg] with x ⟨h1, h2⟩
  have hle : ∀ n : ℕ, f (n * x) ≤ 1 := fun n ↦ by rcases hval (n * x) with h | h <;> linarith
  have hge : ∀ n : ℕ, -1 ≤ f (n * x) := fun n ↦ by rcases hval (n * x) with h | h <;> linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f (n * x)) :=
    isBoundedUnder_of ⟨1, hle⟩
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ f (n * x)) :=
    isBoundedUnder_of ⟨-1, hge⟩
  constructor
  · refine le_antisymm (limsup_le_of_le hbdd'.isCoboundedUnder_le (Eventually.of_forall hle)) ?_
    exact le_limsup_of_frequently_le (h1.mono fun n h ↦ h.ge) hbdd
  · refine le_antisymm ?_ (le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hge))
    exact liminf_le_of_frequently_le (h2.mono fun n h ↦ h.le) hbdd'

/-- Banach's theorem from the addendum: the library theorem
`Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf`. -/
theorem scottish_book_162_banach : type_of% ScottishBook162.scottish_book_162.variants.banach :=
  fun _ hf hper ↦ hper.ae_limsup_eq_essSup_and_liminf_eq_essInf hf

/-- Banach's theorem for Lebesgue measurable `f`: the library theorem
`Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_nullMeasurable`. -/
theorem scottish_book_162_banach_lebesgue :
    type_of% ScottishBook162.scottish_book_162.variants.banach_lebesgue :=
  fun _ hf hper ↦ hper.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_nullMeasurable hf

end Funktor.ScottishBook162
