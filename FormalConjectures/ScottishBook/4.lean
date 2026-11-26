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
# Scottish Book entry 4 (J. Schreier, theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 4,
  p. 54; commentary by R. C. Buck, p. 55.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 4.
- Z. W. Birnbaum, J. Schreier, *Eine Bemerkung zum starken Gesetz der großen Zahlen*, Studia
  Math. 4 (1933), 85–89 (cited in the commentary; a related strong law for selection rules).
- R. C. Buck, H. Pollard, *Convergence and summability properties of subsequences*, Bull. Amer.
  Math. Soc. 49 (1943), 924–931.
-/

@[expose] public section

namespace ScottishBook4

open MeasureTheory Filter Topology

/-- A fair coin on `Bool`. -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- Random subsets of `ℕ`: each `n` is chosen independently with probability `1/2`. -/
noncomputable def randomSubset : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ coin

/-- The Cesàro means `(ξ 0 + ⋯ + ξ (N - 1)) / N`. -/
noncomputable def cesaro (ξ : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ Finset.range N, ξ n) / N

/--
Theorem (Schreier): if `{ξₙ}` is a bounded sequence, summable by the first (Cesàro) mean to `L`,
then almost every subsequence of it is also summable by the first mean to `L`.

"Almost every subsequence" is read with the coin-tossing measure: the indices of the subsequence
are `{n : ω n = true}` in increasing order (`Nat.nth`), `ω` distributed by `randomSubset`. This is
the reading of Buck's commentary (the standard map from 0-1 selection sequences to `[0, 1]`): the
binary-expansion map sends `randomSubset` to Lebesgue measure and is injective off a countable null
set, so both readings have the same null sets. The `ω` with finitely many chosen indices (where
`Nat.nth` gives no subsequence) form a null set. Boundedness cannot be dropped: Buck and Pollard
(1943) give a Cesàro-summable sequence almost none of whose subsequences is Cesàro summable.
Stated as a theorem in the entry; no question is asked. Variant with a biased coin:
`scottish_book_4.variants.biased`.
-/
@[category research solved, AMS 40 60]
theorem scottish_book_4 (ξ : ℕ → ℝ) (L : ℝ) (hb : ∃ C, ∀ n, |ξ n| ≤ C)
    (hξ : Tendsto (cesaro ξ) atTop (𝓝 L)) :
    ∀ᵐ ω ∂randomSubset,
      Tendsto (cesaro fun k ↦ ξ (Nat.nth (fun n ↦ ω n = true) k)) atTop (𝓝 L) := by
  sorry

/-- Random subsets of `ℕ` with bias `p`: each `n` is chosen independently with probability `p`. -/
noncomputable def biasedSubset (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false p

/--
Variant (our generalisation, not in the entry or the commentary): Schreier's theorem for
subsequences chosen with a biased coin, each index independently with probability `p > 0`. (In
Buck's commentary, Mauldin 2015, p. 55, `p` is the probability of `1` in the observed 0-1 sequence,
not a selection probability.) For `p = 0` the statement fails in general: almost surely nothing is
chosen and the "subsequence" is the constant `ξ 0`.
-/
@[category research solved, AMS 40 60]
theorem scottish_book_4.variants.biased (p : unitInterval) (hp : 0 < p) (ξ : ℕ → ℝ) (L : ℝ)
    (hb : ∃ C, ∀ n, |ξ n| ≤ C) (hξ : Tendsto (cesaro ξ) atTop (𝓝 L)) :
    ∀ᵐ ω ∂biasedSubset p,
      Tendsto (cesaro fun k ↦ ξ (Nat.nth (fun n ↦ ω n = true) k)) atTop (𝓝 L) := by
  sorry

end ScottishBook4
