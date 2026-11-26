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
import FormalConjectures.ScottishBook.«87»
import FormalConjecturesForMathlib.MeasureTheory.Function.NonlinearInterpolation.Basic
import FormalConjecturesForMathlib.MeasureTheory.Function.NonlinearInterpolation.Lipschitz

/-!
# Scottish Book Problem 87: proof (positive answer)

Banach asked whether an operator `U` on `[0, 1]` that is Lipschitz in `L^β` (`β ≥ 1`) and satisfies
`‖U x‖_α ≤ M_α ‖x‖_α` on `L^α` (`α > β`) also satisfies such a bound in every `L^γ`, `β < γ < α`.
The answer is yes. The commentary by L. Maligranda in R. D. Mauldin (ed.), *The Scottish Book*, 2nd
ed., Birkhäuser (2015), pp. 166–173, proves it through the K-method of interpolation (a theorem
credited there to Lions, Peetre and Maligranda on semi-Lipschitz interpolation pairs, with the
identification of the real interpolation spaces between `L^β` and `L^α`), and for `α = ∞` gives
Orlicz's theorem (`β = 1`) and its extension by Lorentz and Shimogaki (`β ≥ 1`), proved there by
truncation.

We do not formalise the K-method. The proof below (`MeasureTheory.exists_eLpNorm_le_of_lipschitz`,
in the library, `FormalConjecturesForMathlib/MeasureTheory/Function/NonlinearInterpolation/`) is the
classical proof of the Marcinkiewicz interpolation theorem carried over to a nonlinear operator: at
every height `t` write `U x = (U x - U (clamp t x)) + U (clamp t x)`, bound the first term by
Chebyshev's inequality in `L^β` and the Lipschitz condition, the second by Chebyshev's inequality in
`L^α` (it vanishes for `α = ∞`), and integrate the distribution function with the layer-cake formula
and Tonelli. The constant is `M_γ = (c^γ γ (L^β / (γ - β) + 1/γ + 1/(α - γ)))^(1/γ)` with
`c = M_α + 2` (without the last two terms for `α = ∞`). Only `β > 0` and the finiteness of the
measure are used. We do not claim that this argument is new.
-/

namespace Funktor.ScottishBook87

open MeasureTheory

instance : IsFiniteMeasure _root_.ScottishBook87.μ := by
  unfold _root_.ScottishBook87.μ
  exact isFiniteMeasure_restrict.mpr (by simp)

theorem scottish_book_87 : type_of% _root_.ScottishBook87.scottish_book_87 := by
  intro β α hβ hβα U hUβ L hLip Mα hα γ hβγ hγα
  exact exists_eLpNorm_le_of_lipschitz (zero_lt_one.trans_le hβ).ne' hβγ hγα U hUβ L hLip Mα hα

example : type_of% scottish_book_87 = type_of% _root_.ScottishBook87.scottish_book_87 := rfl

/-- Problem M of the commentary (Lipschitz interpolation in `L^γ`): Orlicz's shift reduces it to the
uniform version of the bound above with `L = M_α = 1`, and simple functions are dense in `L^γ`
(`MeasureTheory.exists_lipschitz_eLpNorm_le`). -/
theorem scottish_book_87_lipschitz :
    type_of% _root_.ScottishBook87.scottish_book_87.variants.lipschitz := by
  intro β α γ hβ hβγ hγα
  exact exists_lipschitz_eLpNorm_le (zero_lt_one.trans_le hβ).ne'
    (hβ.trans hβγ.le) hβγ hγα

example : type_of% scottish_book_87_lipschitz =
    type_of% _root_.ScottishBook87.scottish_book_87.variants.lipschitz := rfl

end Funktor.ScottishBook87
