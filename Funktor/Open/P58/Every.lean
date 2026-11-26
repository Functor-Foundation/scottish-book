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
import Funktor.Open.P58.ExamplesLarge
import Funktor.Open.P58.Tower

/-!
# Scottish Book Problem 58, part (a), for every `N ≥ 3`

For every `N ≥ 3` there are sets of reals `A p B p C` and `A p A₁ p ⋯ p A_N p C`
(`Funktor.Open.P58.part_a`). The case `N = 3` is `three_to_twenty_one` (an explicit certificate);
the cases `N ≥ 4` are `Tm.hasChain_of_four_le` (the chain of ideals, `Tower.lean`).

The sets are countable and scattered, of the form `A = ω·F ⊔ ω·P`, `B = ω·F ⊔ C(P)`,
`Aⱼ = A ⊔ C(Wⱼ)`, where `P = C(z)`, `z = ω·C(v)` for a suitable term `v`, the spaces
`W₁ ⊂ W₂ ⊂ ⋯` grow by one prime at a time, and `F` is the sum of the cones over the proper parts
of `W₁` (`Chain.lean`, `Shorten.lean`, `Greedy.lean`, `First.lean`). For `N ≥ 4` the sets are not
written down explicitly: the proof shows that the lengths obtained from the terms `v` of an
increasing chain cover all numbers (`Inject.lean`, `Count.lean`, `Tower.lean`).

Not reviewed by a human.
-/

namespace Funktor.Open.P58

open ScottishBook58

/-- Scottish Book Problem 58, part (a): for every `N ≥ 3` there are sets of reals `A p B p C` and
`A p A₁ p ⋯ p A_N p C`. -/
theorem part_a : type_of% @scottish_book_58.parts.a := by
  intro N hN
  rcases Nat.lt_or_ge N 4 with h | h
  · exact three_to_twenty_one N hN (by omega)
  · exact Tm.hasChain_of_four_le N h

end Funktor.Open.P58
