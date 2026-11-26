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
# Scottish Book Problem 9 (Mazur, Orlicz; theorem of Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 9, p. 61, with a
  remark of J. Mycielski.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 9,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  arXiv:2603.27867 ("[Ulam] solved Problem 9").
-/

@[expose] public section

namespace ScottishBook9

/--
Theorem (Ulam), recorded in the entry: if `E` is a class of finite sets, each with at most `n`
elements, such that every `n + 1` of these sets have a common element, then some element is common
to all sets of `E`.

"Every `n + 1` of these sets" is read as any `n + 1` sets of `E`, not necessarily distinct, i.e.
every subfamily of at most `n + 1` sets: with exactly `n + 1` distinct sets required, the statement
can fail for families with at most `n` members (e.g. `n = 1`, `E = {∅}`). No nonemptiness
assumption on `E` is needed: for `E = ∅` the hypothesis applied to the empty subfamily gives an
element, and the conclusion holds vacuously.
-/
@[category research solved, AMS 5 52]
theorem scottish_book_9 {α : Type*} (n : ℕ) (E : Set (Finset α))
    (hcard : ∀ s ∈ E, s.card ≤ n)
    (hint : ∀ F : Finset (Finset α), ↑F ⊆ E → F.card ≤ n + 1 → ∃ x, ∀ s ∈ F, x ∈ s) :
    ∃ x, ∀ s ∈ E, x ∈ s := by
  sorry

/--
Strengthening from J. Mycielski's remark under the problem in the 2015 edition (p. 61): the sets
of `E` need not be finite; it suffices that `E` contains a set with fewer than `m` elements and that
every `m` sets of `E` have a common element. As in the main statement, "every `m` sets" is read as
every subfamily of at most `m` sets. With `m = n + 1` this gives the main statement. The
hypotheses are satisfiable only for `m ≥ 2` (for `m ≤ 1` the small set is empty and the
one-member subfamily `{∅}` has no common element); e.g. `m = 2`, `E = {{0}, {0, 1}, ℕ}`.
-/
@[category research solved, AMS 5 52]
theorem scottish_book_9.variants.mycielski {α : Type*} (m : ℕ) (E : Set (Set α))
    (hsmall : ∃ S ∈ E, S.encard < m)
    (hint : ∀ F : Finset (Set α), ↑F ⊆ E → F.card ≤ m → ∃ x, ∀ s ∈ F, x ∈ s) :
    ∃ x, ∀ s ∈ E, x ∈ s := by
  sorry

end ScottishBook9
