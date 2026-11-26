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
import Funktor.Open.P58.General

/-!
# Scottish Book Problem 58 (Ruziewicz), part (a) for `3 ≤ N ≤ 7`

For each `N` from 3 to 7 we give terms `z₁`, `z₂` and a list of `N` terms that pass the test
`Tm.check`; by `Tm.example_of_check` this yields sets of reals `A p B p C` and
`A p A₁ p ⋯ p A_N p C`. The test is evaluated by the kernel (`decide`).

Notation: `sg = C(pt)` (a convergent sequence), `ww = C(ω·pt)`, `t0 = ω·sg`, `g1 = C(sg)`,
`g2 = C(t0)`, `g3 = C(ww)`, `g5 = C(ω·ww)`.
-/

namespace Funktor.Open.P58

open ScottishBook58 Tm

namespace Examples

/-- A convergent sequence. -/
def sg : Tm := cone pt

/-- A point with a sequence of infinite discrete sets converging to it. -/
def ww : Tm := cone (om pt)

/-- Countably many convergent sequences. -/
def t0 : Tm := om sg

/-- The cone over convergent sequences. -/
def g1 : Tm := cone sg

/-- The cone over `t0`. -/
def g2 : Tm := cone t0

/-- The cone over `ww`. -/
def g3 : Tm := cone ww

/-- The cone over countably many copies of `ww`. -/
def g5 : Tm := cone (om ww)

theorem check3 : check t0 ww [om ww, g1, g3] = true := by decide

theorem check4 : check g1 (om ww) [g3, g2, cone (sum t0 ww), g5] = true := by decide

theorem check5 : check (om ww) g1 [om g1, g3, g2, cone (sum t0 ww), cone g1] = true := by decide

theorem check6 : check g3 (om g1)
    [g2, cone (sum ww t0), g5, cone g1, cone (sum g1 (om ww)), cone (om g1)] = true := by decide

theorem check7 : check (om g1) g3
    [om g3, g2, cone (sum t0 ww), cone g1, g5, cone (sum (om ww) g1), cone g3] = true := by
  decide

end Examples

open Examples in
/-- Scottish Book Problem 58, part (a) for `3 ≤ N ≤ 7`. -/
theorem three_to_seven : type_of% @scottish_book_58.variants.three_to_seven := by
  intro N hN hN'
  interval_cases N
  · exact example_of_check _ _ _ check3
  · exact example_of_check _ _ _ check4
  · exact example_of_check _ _ _ check5
  · exact example_of_check _ _ _ check6
  · exact example_of_check _ _ _ check7

end Funktor.Open.P58
