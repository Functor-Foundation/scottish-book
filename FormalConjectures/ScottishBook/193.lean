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
# Scottish Book Problem 193 (H. Steinhaus)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 193.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 281–282, commentary by
  W. A. Beyer: the figures seem to come from what Steinhaus called the Banach match box problem;
  they make some sense if "median" is read as "mean" and the value `0.45` of the Los Alamos
  edition is read as `0.95` (possible transcription errors).
- [Fe57] W. Feller, *An Introduction to Probability Theory and its Applications*, Vol. 1, 2nd ed.,
  Wiley 1957, p. 157 (the distribution).

The entry is not a question: it lists numerical values for two boxes of matches (the "expected"
number `7`, in LA-6832 also a "median" number `9`, probabilities for fewer than `9`, `18`, `27`
matches, the "probable" number `6`). LA-6832 says "five matches" and has `0.45` for `18`; the 2015
edition prints "fifty", `0.95`, and omits the "median" line. We follow the 2015 edition: with five
matches per box the mean would be about `2.5`, not `7`. Following Beyer's commentary we read the
entry as the Banach match box problem: a smoker carries two boxes, each with `N` matches, picks
one of them at random (fair coin, independently) each time he needs a match, and we ask for the
number of matches left in the other box at the moment he first finds the chosen box empty. Both
statements below are recorded as readings of the entry, not as its literal content. (Beyer's two
corrections, "median" read as "mean" and `0.45` read as `0.95`, are not needed for our reading of
the figures in `variants.fifty`.)

Modelling choices. A run is a sequence of `2N + 1` fair coin tosses (`true` = left box), all
`2 ^ (2N + 1)` sequences equally likely; `2N + 1` picks always suffice, since after `2N` matches
both boxes are empty (`remaining_test_one`, `remaining_test_two` check the model against the formula
for `N = 1, 2`). The outcome is computed by simulating the boxes.
-/

@[expose] public section

namespace ScottishBook193

open Finset

/-- One pick. The state is either `.inl (l, r)`, the numbers of matches in the left and right box,
or `.inr k` once a box has been found empty with `k` matches in the other box. Picking a box with
`0` matches ends the run; otherwise one match is taken from it. -/
def step : (ℕ × ℕ) ⊕ ℕ → Bool → (ℕ × ℕ) ⊕ ℕ
  | .inr k, _ => .inr k
  | .inl (l, r), true => if l = 0 then .inr r else .inl (l - 1, r)
  | .inl (l, r), false => if r = 0 then .inr l else .inl (l, r - 1)

/-- The number of matches in the other box when the smoker first finds a box empty, for the pick
sequence `ω` (`true` = left box), both boxes starting with `N` matches. (The value `0` in the second
branch is never used: within `2N + 1` picks a box is always found empty.) -/
def remaining (N : ℕ) (ω : Fin (2 * N + 1) → Bool) : ℕ :=
  match (List.ofFn ω).foldl step (.inl (N, N)) with
  | .inr k => k
  | .inl _ => 0

/--
Banach's match box problem (Feller [Fe57, p. 157]): the probability that `k` matches are left in
the other box is `C(2N − k, N) / 2 ^ (2N − k)` for `0 ≤ k ≤ N`.

A reading of the entry following Beyer's commentary (Mauldin 2015, pp. 281–282); the entry itself
only lists numbers.
-/
@[category textbook, AMS 60]
theorem scottish_book_193.variants.distribution (N k : ℕ) (hk : k ≤ N) :
    (#{ω : Fin (2 * N + 1) → Bool | remaining N ω = k} : ℚ) / 2 ^ (2 * N + 1) =
      (2 * N - k).choose N / 2 ^ (2 * N - k) := by
  sorry

/--
Steinhaus' figures for two boxes of fifty matches, as far as they can be read: the expected number
of matches left in the other box is `7` after rounding (it is `≈ 7.04`), and `6` is a median
(`P(K ≤ 5) < 1/2 ≤ P(K ≤ 6)`; the entry: the probable number is `6`, the probability that `K < 6`
is `0.5`; in fact `P(K < 6) ≈ 0.46` and `P(K ≤ 6) ≈ 0.53`).

This reading takes "expected" as the mean and "probable" as the median, so it uses neither of the
two corrections proposed by Beyer, and it does not use the "median" number `9` of LA-6832 (the
median is `6`). The other figures (probabilities `0.68`, `0.95` (LA-6832: `0.45`), `0.997` for
`K < 9, 18, 27`) are not recorded; the exact values are `≈ 0.65, 0.95, 0.998` for `K < 9, 18, 27`
(the inequality sign is lost in the 2015 printing; LA-6832 has `<`) and `≈ 0.71, 0.96, 0.999` for
`K ≤ 9, 18, 27`. Our observation (not in the commentary): all figures of the entry, the "median"
`9` included, are those of a half-normal approximation `|X|`, `X` centred normal with `σ = 9`
(mean `σ √(2/π) ≈ 7.2`, median (the old "probable error") `≈ 0.674 σ ≈ 6.1`,
`P(|X| ≤ σ, 2σ, 3σ) ≈ 0.68, 0.95, 0.997`, and `σ = 9` itself, the exact `√E[K²]` being `≈ 8.88`),
which fits the remark that the exact solution requires lengthy computations.
-/
@[category textbook, AMS 60]
theorem scottish_book_193.variants.fifty :
    let P : ℕ → ℚ := fun m ↦ (#{ω : Fin (2 * 50 + 1) → Bool | remaining 50 ω ≤ m} : ℚ) / 2 ^ 101
    let E : ℚ := (∑ ω : Fin (2 * 50 + 1) → Bool, (remaining 50 ω : ℚ)) / 2 ^ 101
    13 / 2 ≤ E ∧ E < 15 / 2 ∧ P 5 < 1 / 2 ∧ 1 / 2 ≤ P 6 := by
  sorry

/-- Sanity check of the model for `N = 1`: one match is left with probability `1/2`. -/
@[category test, AMS 60]
theorem remaining_test_one :
    (#{ω : Fin 3 → Bool | remaining 1 ω = 0},
      #{ω : Fin 3 → Bool | remaining 1 ω = 1}) = (4, 4) := by
  decide

/-- Sanity check of the model for `N = 2` against Feller's formula: `C(4 − k, 2) · 2 ^ (k + 1)`
runs out of `32` end with `k` matches, i.e. `12, 12, 8`. -/
@[category test, AMS 60]
theorem remaining_test_two :
    (#{ω : Fin 5 → Bool | remaining 2 ω = 0}, #{ω : Fin 5 → Bool | remaining 2 ω = 1},
      #{ω : Fin 5 → Bool | remaining 2 ω = 2}) = (12, 12, 8) := by
  decide

end ScottishBook193
