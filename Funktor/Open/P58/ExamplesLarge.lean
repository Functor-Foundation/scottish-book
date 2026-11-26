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
import Funktor.Open.P58.Examples

/-!
# Scottish Book Problem 58 (Ruziewicz), part (a) for `3 ≤ N ≤ 21`

Certificates for `8 ≤ N ≤ 21`: terms `z₁`, `z₂`, `W` and a list of `N` terms that pass the test
`Tm.checkGen` (the first point of the long chain is a point over `W`). The certificates were found
by a search (not part of the proof); the test is evaluated by the kernel (`decide`).
-/

namespace Funktor.Open.P58

open ScottishBook58 Tm

namespace Examples

theorem checkGen8 :
    checkGen (cone (cone (om pt))) (om (cone (cone pt))) (cone (om (cone pt))) [(om (cone (om
    pt))), (om (cone (cone pt))), (cone (cone (om pt))), (cone (sum (cone (om pt)) (om (cone
    pt)))), (cone (om (cone (om pt)))), (cone (cone (cone pt))), (cone (sum (cone (cone pt)) (om
    (cone (om pt))))), (cone (om (cone (cone pt))))] = true := by
  decide

theorem checkGen9 :
    checkGen (sum (cone (cone (om pt))) (sum (om (cone (cone pt))) (cone (om (cone pt))))) (om
    (cone (cone (om pt)))) (cone (sum (cone (om pt)) (om (cone pt)))) [(cone (om (cone (om pt)))),
    (om (cone (cone pt))), (om (cone (cone (om pt)))), (cone (cone (cone pt))), (cone (sum (cone
    (cone pt)) (om (cone (om pt))))), (cone (om (cone (cone pt)))), (cone (cone (cone (om pt)))),
    (cone (sum (cone (cone (om pt))) (om (cone (cone pt))))), (cone (om (cone (cone (om pt)))))] =
    true := by
  decide

theorem checkGen10 :
    checkGen (sum (cone (om (cone pt))) (sum (om (cone (cone pt))) (cone (cone (om pt))))) (om
    (cone (om (cone pt)))) (cone (sum (cone (om pt)) (om (cone pt)))) [(cone (om (cone (om pt)))),
    (om (cone (cone pt))), (cone (cone (cone pt))), (cone (sum (cone (cone pt)) (om (cone (om
    pt))))), (cone (om (cone (cone pt)))), (om (cone (om (cone pt)))), (cone (cone (om (cone
    pt)))), (cone (sum (cone (om (cone pt))) (om (cone (om pt))))), (cone (sum (cone (om (cone
    pt))) (om (cone (cone pt))))), (cone (om (cone (om (cone pt)))))] = true := by
  decide

theorem checkGen11 :
    checkGen (sum (cone (cone (om pt))) (sum (cone (om (cone pt))) (om (cone (cone pt))))) (cone
    (sum (om (cone pt)) (cone (om pt)))) (cone (om (cone (om pt)))) [(om (cone (cone pt))), (om
    (cone (cone (om pt)))), (om (cone (om (cone pt)))), (om (cone (sum (om (cone pt)) (cone (om
    pt))))), (cone (cone (cone pt))), (cone (cone (om (cone pt)))), (cone (sum (om (cone (om pt)))
    (cone (cone pt)))), (cone (sum (om (cone (om pt))) (cone (om (cone pt))))), (cone (cone (cone
    (om pt)))), (cone (sum (cone (cone (om pt))) (cone (om (cone pt))))), (cone (cone (sum (om
    (cone pt)) (cone (om pt)))))] = true := by
  decide

theorem checkGen12 :
    checkGen (cone (cone (cone pt))) (cone (om (cone (om pt)))) (sum (cone (om (cone (om pt))))
    (om (cone (cone pt)))) [(om (cone (om (cone pt)))), (om (cone (cone (om pt)))), (om (cone (sum
    (cone (om pt)) (om (cone pt))))), (om (cone (om (cone (om pt))))), (cone (cone (cone pt))),
    (cone (sum (om (cone (om pt))) (cone (cone pt)))), (cone (cone (cone (om pt)))), (cone (cone
    (om (cone pt)))), (cone (sum (cone (om (cone pt))) (om (cone (om pt))))), (cone (sum (cone (om
    (cone pt))) (cone (cone (om pt))))), (cone (cone (sum (cone (om pt)) (om (cone pt))))), (cone
    (cone (om (cone (om pt)))))] = true := by
  decide

theorem checkGen13 :
    checkGen (sum (om (cone (om (cone (om pt))))) (cone (cone (sum (om (cone pt)) (cone (om
    pt)))))) (cone (om (cone (cone pt)))) (cone (cone (om (cone (om pt))))) [(cone (om (cone (cone
    pt)))), (om (cone (cone (cone pt)))), (om (cone (sum (cone (cone pt)) (om (cone (om pt)))))),
    (om (cone (om (cone (cone pt))))), (cone (sum (om (cone (cone pt))) (cone (om (cone pt))))),
    (cone (sum (om (cone (cone pt))) (cone (cone (om pt))))), (cone (sum (om (cone (cone pt)))
    (sum (cone (cone (om pt))) (cone (om (cone pt)))))), (cone (sum (om (cone (cone pt))) (cone
    (sum (om (cone pt)) (cone (om pt)))))), (cone (cone (cone (cone pt)))), (cone (sum (cone (om
    (cone (om pt)))) (om (cone (cone pt))))), (cone (sum (cone (om (cone (om pt)))) (cone (cone
    (cone pt))))), (cone (cone (sum (cone (cone pt)) (om (cone (om pt)))))), (cone (cone (om (cone
    (cone pt)))))] = true := by
  decide

theorem checkGen14 :
    checkGen (cone (cone (cone pt))) (cone (om (cone (om pt)))) (om (cone (om (cone pt)))) [(cone
    (cone (om pt))), (cone (sum (cone (om pt)) (om (cone pt)))), (cone (om (cone (om pt)))), (om
    (cone (cone (om pt)))), (om (cone (sum (cone (om pt)) (om (cone pt))))), (om (cone (om (cone
    (om pt))))), (cone (cone (cone pt))), (cone (sum (om (cone (om pt))) (cone (cone pt)))), (cone
    (cone (cone (om pt)))), (cone (cone (om (cone pt)))), (cone (sum (cone (om (cone pt))) (om
    (cone (om pt))))), (cone (sum (cone (om (cone pt))) (cone (cone (om pt))))), (cone (cone (sum
    (cone (om pt)) (om (cone pt))))), (cone (cone (om (cone (om pt)))))] = true := by
  decide

theorem checkGen15 :
    checkGen (sum (cone (sum (om (cone pt)) (cone (om pt)))) (sum (om (cone (cone (om pt)))) (om
    (cone (om (cone pt)))))) (cone (cone (cone pt))) (om (cone (sum (om (cone pt)) (cone (om
    pt))))) [(cone (cone (cone pt))), (om (cone (cone (cone pt)))), (cone (cone (om (cone pt)))),
    (cone (om (cone (om pt)))), (cone (sum (om (cone (om pt))) (cone (cone pt)))), (cone (sum (om
    (cone (om pt))) (cone (om (cone pt))))), (cone (cone (cone (om pt)))), (cone (sum (cone (cone
    (om pt))) (cone (om (cone pt))))), (cone (cone (sum (om (cone pt)) (cone (om pt))))), (cone
    (om (cone (cone pt)))), (cone (sum (om (cone (cone pt))) (cone (om (cone pt))))), (cone (sum
    (om (cone (cone pt))) (cone (cone (om pt))))), (cone (sum (om (cone (cone pt))) (sum (cone
    (cone (om pt))) (cone (om (cone pt)))))), (cone (sum (om (cone (cone pt))) (cone (sum (om
    (cone pt)) (cone (om pt)))))), (cone (cone (cone (cone pt))))] = true := by
  decide

theorem checkGen16 :
    checkGen (sum (om (cone (cone pt))) (cone (om (cone (om pt))))) (cone (cone (cone pt))) (sum
    (cone (cone (cone pt))) (cone (om (cone (om pt))))) [(om (cone (cone (om pt)))), (om (cone (om
    (cone pt)))), (om (cone (sum (om (cone pt)) (cone (om pt))))), (om (cone (cone (cone pt)))),
    (cone (cone (om (cone pt)))), (cone (sum (om (cone (om pt))) (cone (cone pt)))), (cone (sum
    (om (cone (om pt))) (cone (om (cone pt))))), (cone (cone (cone (om pt)))), (cone (sum (cone
    (cone (om pt))) (cone (om (cone pt))))), (cone (cone (sum (om (cone pt)) (cone (om pt))))),
    (cone (om (cone (cone pt)))), (cone (sum (om (cone (cone pt))) (cone (om (cone pt))))), (cone
    (sum (om (cone (cone pt))) (cone (cone (om pt))))), (cone (sum (om (cone (cone pt))) (sum
    (cone (cone (om pt))) (cone (om (cone pt)))))), (cone (sum (om (cone (cone pt))) (cone (sum
    (om (cone pt)) (cone (om pt)))))), (cone (cone (cone (cone pt))))] = true := by
  decide

theorem checkGen17 :
    checkGen (sum (cone (sum (om (cone (om pt))) (cone (om (cone pt))))) (cone (cone (cone (om
    pt))))) (cone (om (cone (cone pt)))) (cone (sum (cone (cone (om pt))) (cone (om (cone pt)))))
    [(cone (om (cone (cone pt)))), (om (cone (sum (cone (om pt)) (om (cone pt))))), (om (cone (om
    (cone (om pt))))), (om (cone (cone (cone pt)))), (om (cone (sum (cone (cone pt)) (om (cone (om
    pt)))))), (om (cone (om (cone (cone pt))))), (cone (cone (sum (om (cone pt)) (cone (om
    pt))))), (cone (cone (om (cone (om pt))))), (cone (sum (om (cone (cone pt))) (cone (om (cone
    pt))))), (cone (sum (om (cone (cone pt))) (cone (cone (om pt))))), (cone (sum (om (cone (cone
    pt))) (sum (cone (cone (om pt))) (cone (om (cone pt)))))), (cone (sum (om (cone (cone pt)))
    (cone (sum (om (cone pt)) (cone (om pt)))))), (cone (cone (cone (cone pt)))), (cone (sum (cone
    (om (cone (om pt)))) (om (cone (cone pt))))), (cone (sum (cone (om (cone (om pt)))) (cone
    (cone (cone pt))))), (cone (cone (sum (cone (cone pt)) (om (cone (om pt)))))), (cone (cone (om
    (cone (cone pt)))))] = true := by
  decide

theorem checkGen18 :
    checkGen (sum (cone (sum (om (cone pt)) (cone (om pt)))) (om (cone (om (cone pt))))) (cone
    (cone (cone pt))) (cone (om (cone (om pt)))) [(om (cone (cone pt))), (cone (cone (cone pt))),
    (om (cone (cone (om pt)))), (om (cone (om (cone pt)))), (om (cone (sum (om (cone pt)) (cone
    (om pt))))), (om (cone (cone (cone pt)))), (cone (cone (om (cone pt)))), (cone (sum (om (cone
    (om pt))) (cone (cone pt)))), (cone (sum (om (cone (om pt))) (cone (om (cone pt))))), (cone
    (cone (cone (om pt)))), (cone (sum (cone (cone (om pt))) (cone (om (cone pt))))), (cone (cone
    (sum (om (cone pt)) (cone (om pt))))), (cone (om (cone (cone pt)))), (cone (sum (om (cone
    (cone pt))) (cone (om (cone pt))))), (cone (sum (om (cone (cone pt))) (cone (cone (om pt))))),
    (cone (sum (om (cone (cone pt))) (sum (cone (cone (om pt))) (cone (om (cone pt)))))), (cone
    (sum (om (cone (cone pt))) (cone (sum (om (cone pt)) (cone (om pt)))))), (cone (cone (cone
    (cone pt))))] = true := by
  decide

theorem checkGen19 :
    checkGen (sum (om (cone (cone pt))) (cone (om (cone (om pt))))) (cone (cone (cone pt))) (om
    (cone (cone (om pt)))) [(cone (om (cone pt))), (cone (sum (om (cone pt)) (cone (om pt)))),
    (cone (cone (cone pt))), (om (cone (om (cone pt)))), (om (cone (sum (om (cone pt)) (cone (om
    pt))))), (om (cone (cone (cone pt)))), (cone (cone (om (cone pt)))), (cone (om (cone (om
    pt)))), (cone (sum (om (cone (om pt))) (cone (cone pt)))), (cone (sum (om (cone (om pt)))
    (cone (om (cone pt))))), (cone (cone (cone (om pt)))), (cone (sum (cone (cone (om pt))) (cone
    (om (cone pt))))), (cone (cone (sum (om (cone pt)) (cone (om pt))))), (cone (om (cone (cone
    pt)))), (cone (sum (om (cone (cone pt))) (cone (om (cone pt))))), (cone (sum (om (cone (cone
    pt))) (cone (cone (om pt))))), (cone (sum (om (cone (cone pt))) (sum (cone (cone (om pt)))
    (cone (om (cone pt)))))), (cone (sum (om (cone (cone pt))) (cone (sum (om (cone pt)) (cone (om
    pt)))))), (cone (cone (cone (cone pt))))] = true := by
  decide

theorem checkGen20 :
    checkGen (sum (cone (om (cone (om pt)))) (cone (cone (om (cone pt))))) (cone (sum (cone (cone
    pt)) (om (cone (om pt))))) (cone (om (cone (cone pt)))) [(om (cone (om (cone pt)))), (om (cone
    (cone (om pt)))), (om (cone (sum (cone (om pt)) (om (cone pt))))), (om (cone (om (cone (om
    pt))))), (om (cone (cone (cone pt)))), (om (cone (sum (cone (cone pt)) (om (cone (om pt)))))),
    (cone (cone (cone (om pt)))), (cone (sum (om (cone (cone pt))) (cone (cone (om pt))))), (cone
    (cone (om (cone pt)))), (cone (sum (om (cone (om pt))) (cone (om (cone pt))))), (cone (sum
    (cone (cone (om pt))) (cone (om (cone pt))))), (cone (cone (sum (om (cone pt)) (cone (om
    pt))))), (cone (cone (om (cone (om pt))))), (cone (sum (om (cone (cone pt))) (cone (om (cone
    pt))))), (cone (sum (om (cone (cone pt))) (sum (cone (cone (om pt))) (cone (om (cone pt)))))),
    (cone (sum (om (cone (cone pt))) (cone (sum (om (cone pt)) (cone (om pt)))))), (cone (cone
    (cone (cone pt)))), (cone (sum (cone (om (cone (om pt)))) (om (cone (cone pt))))), (cone (sum
    (cone (om (cone (om pt)))) (cone (cone (cone pt))))), (cone (cone (sum (cone (cone pt)) (om
    (cone (om pt))))))] = true := by
  decide

theorem checkGen21 :
    checkGen (sum (om (cone (om (cone pt)))) (sum (cone (cone (cone pt))) (cone (om (cone (om
    pt)))))) (cone (cone (om (cone pt)))) (cone (sum (om (cone (om pt))) (cone (cone pt)))) [(om
    (cone (om (cone pt)))), (cone (cone (om (cone pt)))), (om (cone (cone (om pt)))), (om (cone
    (sum (om (cone pt)) (cone (om pt))))), (om (cone (cone (cone pt)))), (om (cone (cone (om (cone
    pt))))), (cone (sum (om (cone (om pt))) (cone (om (cone pt))))), (cone (cone (cone (om pt)))),
    (cone (sum (cone (cone (om pt))) (cone (om (cone pt))))), (cone (cone (sum (om (cone pt))
    (cone (om pt))))), (cone (om (cone (cone pt)))), (cone (sum (om (cone (cone pt))) (cone (om
    (cone pt))))), (cone (om (cone (om (cone pt))))), (cone (sum (om (cone (cone pt))) (cone (cone
    (om pt))))), (cone (sum (om (cone (cone pt))) (sum (cone (cone (om pt))) (cone (om (cone
    pt)))))), (cone (sum (om (cone (cone pt))) (cone (sum (om (cone pt)) (cone (om pt)))))), (cone
    (cone (cone (cone pt)))), (cone (sum (om (cone (om (cone pt)))) (cone (cone (om pt))))), (cone
    (sum (om (cone (om (cone pt)))) (cone (sum (om (cone pt)) (cone (om pt)))))), (cone (sum (om
    (cone (om (cone pt)))) (cone (cone (cone pt))))), (cone (cone (cone (om (cone pt)))))] = true
    := by
  decide

end Examples

open Examples in
/-- Scottish Book Problem 58, part (a) for `3 ≤ N ≤ 21`. -/
theorem three_to_twenty_one : type_of% @scottish_book_58.variants.three_to_twenty_one := by
  intro N hN hN'
  interval_cases N
  · exact example_of_check _ _ _ check3
  · exact example_of_check _ _ _ check4
  · exact example_of_check _ _ _ check5
  · exact example_of_check _ _ _ check6
  · exact example_of_check _ _ _ check7
  · exact example_of_checkGen _ _ _ _ checkGen8
  · exact example_of_checkGen _ _ _ _ checkGen9
  · exact example_of_checkGen _ _ _ _ checkGen10
  · exact example_of_checkGen _ _ _ _ checkGen11
  · exact example_of_checkGen _ _ _ _ checkGen12
  · exact example_of_checkGen _ _ _ _ checkGen13
  · exact example_of_checkGen _ _ _ _ checkGen14
  · exact example_of_checkGen _ _ _ _ checkGen15
  · exact example_of_checkGen _ _ _ _ checkGen16
  · exact example_of_checkGen _ _ _ _ checkGen17
  · exact example_of_checkGen _ _ _ _ checkGen18
  · exact example_of_checkGen _ _ _ _ checkGen19
  · exact example_of_checkGen _ _ _ _ checkGen20
  · exact example_of_checkGen _ _ _ _ checkGen21

end Funktor.Open.P58
