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
import Funktor.Open.P58.CheckerMulti

/-!
# Certificates with several absorbing cones: one top point, every `N` from 4 to 8

For `z₂ = ω·C(σ)` (so the top point of all chains is the same, `C(C(ω·C(σ)))`) the length `N` of
the long chain takes every value from 4 to 8, depending on the first point of the chain and on the
absorbing part of the flag. For `N = 6` and `N = 7` the absorbing part consists of two cones, which
is not possible with the flags of `Checker.lean`.

Notation: `σ = C(pt)`, `w = C(ω·pt)`, `g₁ = C(σ)`, `g₂ = C(ω·σ)`, `g₃ = C(w)`,
`g₄ = C(ω·σ ⊔ w)`, `g₅ = C(ω·w)`.
-/

namespace Funktor.Open.P58

open ScottishBook58

namespace Tm

namespace MultiEx

/-- `σ`: a convergent sequence with its limit. -/
def sg : Tm := cone pt
/-- `w`: a point over a countable discrete space. -/
def ww : Tm := cone (om pt)
/-- `g₁ = C(σ)`. -/
def g1 : Tm := cone sg
/-- `g₂ = C(ω·σ)`. -/
def g2 : Tm := cone (om sg)
/-- `g₃ = C(w)`. -/
def g3 : Tm := cone ww
/-- `g₄ = C(ω·σ ⊔ w)`. -/
def g4 : Tm := cone (sum (om sg) ww)
/-- `g₅ = C(ω·w)`. -/
def g5 : Tm := cone (om ww)
/-- The blocks of the cone `P`. -/
def z2 : Tm := om g1
/-- The last four blocks added in every chain. -/
def tail : List Tm := [om g1, cone g1, cone (sum (om ww) g1), cone (om g1)]

theorem mcheck8 : mcheck (cone g3) z2 g2 ([om ww, g3, g4, g5] ++ tail) = true := by decide

theorem mcheck7 :
    mcheck (sum (cone g3) (cone g2)) z2 (sum (om ww) g2) ([g3, g4, g5] ++ tail) = true := by
  decide

theorem mcheck6 :
    mcheck (sum (cone (sum (om ww) g2)) (cone g3)) z2 (sum g3 g2) ([g4, g5] ++ tail) = true := by
  decide

theorem mcheck5 : mcheck (cone (sum g2 g3)) z2 g4 ([g5] ++ tail) = true := by decide

theorem mcheck4 : mcheck (cone (sum g4 (om ww))) z2 g5 tail = true := by decide

/-- An example with `N = 7` whose flag has two absorbing cones. -/
theorem seven : ∃ (A B C : Set ℝ) (As : Fin 9 → Set ℝ), Precedes A B ∧ Precedes B C ∧
    As 0 = A ∧ As (Fin.last _) = C ∧ ∀ i : Fin 8, Precedes (As i.castSucc) (As i.succ) :=
  example_of_mcheck _ _ _ _ mcheck7

end MultiEx

end Tm

end Funktor.Open.P58
