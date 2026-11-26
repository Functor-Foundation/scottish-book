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
# Scottish Book Problem 116 (Schreier, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 116.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 116.
- Commentaries in Mauldin (2015): H. Niederreiter (first edition, p. 209: open in general;
  uniformly distributed products for suitably re-indexed sequences, by Veech's theorem
  [Ve71]); J. Bourgain and P. P. Varjú (second edition, pp. 209–211: positive answer for compact
  metrizable groups by [HM11, Theorem 3.12], sketched via Breiman's law of large numbers [Br60]
  and uniqueness of the stationary measure; on the premise "almost every pair generates a dense
  subgroup", which needs connectedness and a base of small cardinality, Hofmann–Morris (1990),
  Auerbach (1934), and Schreier–Ulam (1935) in the sense of Baire category).
- [Ve71] W. A. Veech, *Some questions of uniform distribution*, Ann. of Math. (2) 94 (1971),
  125–138.
- [Br60] L. Breiman, *The strong law of large numbers for a class of Markov chains*, Ann. Math.
  Statist. 31 (1960), 801–803.
- [HM11] G. Högnäs and A. Mukherjea, *Probability Measures on Semigroups*, 2nd ed., Springer
  (2011).
- [BE13] Berger and Evans, Stoch. Dyn. 13 (2013), as cited in B. Borda, arXiv:1906.09432 (the random
  walk of an adapted measure on a compact metrizable group is almost surely equidistributed).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ScottishBook116

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The products `f₁, f₁f₂, f₁f₂f₃, …` where `fₖ = φ` if `cₖ = false` and `fₖ = ψ` if
`cₖ = true`. -/
def walk (φ ψ : G) (c : ℕ → Bool) : ℕ → G
  | 0 => if c 0 then ψ else φ
  | n + 1 => walk φ ψ c n * if c (n + 1) then ψ else φ

/-- The fair coin-tossing measure on sequences of `0`s and `1`s. -/
noncomputable def coin : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ (PMF.uniformOfFintype Bool).toMeasure

open Classical in
/--
Let `G` be a compact group, and let `φ, ψ ∈ G` generate a dense subgroup (Schreier and Ulam take
this as known for almost every pair; the second-edition commentary notes that this premise needs
connectedness, so we assume it for the given pair; `variants.ae_pair` has the book's order of
quantifiers). For almost every sequence `(cₙ)` of `0`s and `1`s the
sequence `f₁, f₁f₂, f₁f₂f₃, …` is dense in `G`, and even uniformly distributed: for every region
`V` the proportion of the first `n` products lying in `V` tends to the Haar measure of `V`.

We state uniform distribution for open sets whose boundary is Haar-null (for an arbitrary open
set the limit can fail: if `G` is infinite, a union of small balls around the countably many
points of the walk is open, has Haar measure `< 1` and frequency `1`), with Haar measure
normalized to `1`, and assume `G` second countable (metrizable), the setting of the
second-edition commentary. Yes: [HM11, Theorem 3.12] (Bourgain and Varjú, Mauldin 2015,
pp. 209–211); also Berger–Evans [BE13]. The last part of the problem (two measure preserving
transformations of a space) is not formalized.

A self-contained Lean proof (orthogonal martingale differences, stationary limits of the
empirical measures and a maximum principle, the standard scheme; no Peter–Weyl theory) is
`Funktor.ScottishBook116.scottish_book_116`.
-/
@[category research solved, AMS 22 60]
theorem scottish_book_116 (φ ψ : G)
    (hd : Dense ((Subgroup.closure {φ, ψ} : Subgroup G) : Set G)) :
    ∀ᵐ c ∂coin, ∀ V : Set G, IsOpen V → Measure.haarMeasure ⊤ (frontier V) = 0 →
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter fun k ↦ walk φ ψ c k ∈ V).card : ENNReal) / n)
        atTop (𝓝 (Measure.haarMeasure ⊤ V)) := by
  sorry

/--
The first question of the entry, as asked: for almost every sequence `(cₙ)` the products
`f₁, f₁f₂, f₁f₂f₃, …` are dense in `G` (under the same hypotheses as `scottish_book_116`; it
follows from the uniform distribution there, since every nonempty open set contains an open set of
positive Haar measure whose boundary is Haar-null).
-/
@[category research solved, AMS 22 60]
theorem scottish_book_116.variants.dense (φ ψ : G)
    (hd : Dense ((Subgroup.closure {φ, ψ} : Subgroup G) : Set G)) :
    ∀ᵐ c ∂coin, Dense (Set.range (walk φ ψ c)) := by
  sorry

open Classical in
/--
The book's order of quantifiers: if almost every pair `(φ, ψ)` (for the product of Haar measures)
generates a dense subgroup, then for almost every pair and almost every sequence `(cₙ)` the
products are uniformly distributed (tested as in `scottish_book_116`). The hypothesis is the
premise "it is known" of the entry; by the second-edition commentary (p. 209) it needs `G`
connected.
-/
@[category research solved, AMS 22 60]
theorem scottish_book_116.variants.ae_pair
    (h : ∀ᵐ p : G × G ∂(Measure.haarMeasure ⊤).prod (Measure.haarMeasure ⊤),
      Dense ((Subgroup.closure {p.1, p.2} : Subgroup G) : Set G)) :
    ∀ᵐ p : G × G ∂(Measure.haarMeasure ⊤).prod (Measure.haarMeasure ⊤), ∀ᵐ c ∂coin,
      ∀ V : Set G, IsOpen V → Measure.haarMeasure ⊤ (frontier V) = 0 →
        Tendsto (fun n : ℕ ↦
          (((Finset.range n).filter fun k ↦ walk p.1 p.2 c k ∈ V).card : ENNReal) / n)
          atTop (𝓝 (Measure.haarMeasure ⊤ V)) := by
  sorry

end ScottishBook116
