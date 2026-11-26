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
# Scottish Book Problem 80 (S. Mazur)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 80 (indices of the
  classes partly garbled in the scan).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 160–161 (commentary by
  R. D. Mauldin: the upper estimates are known, their sharpness is open in general; step (a) holds
  for compact `E`; special cases by Sikorski and by Engelking, Hołsztyński and Sikorski).
-/

@[expose] public section

namespace ScottishBook80

/-- The classes `F_k` of the Borel hierarchy: `F 0` are the closed sets, `F 1 = F_σ`,
`F 2 = F_σδ`, `F 3 = F_σδσ`, …: countable unions of sets of the previous class at odd levels and
countable intersections at even levels. -/
def F {X : Type*} [TopologicalSpace X] : ℕ → Set (Set X)
  | 0 => {s | IsClosed s}
  | k + 1 => if Even k then {s | ∃ t : ℕ → Set X, (∀ n, t n ∈ F k) ∧ s = ⋃ n, t n}
      else {s | ∃ t : ℕ → Set X, (∀ n, t n ∈ F k) ∧ s = ⋂ n, t n}

/-- `R^ω`: the sequences all of whose terms lie in `R`, a subset of the sequence space `E^ℕ`
(product topology, which is the topology of Mazur's complete metric on sequences). -/
def seqs {E : Type*} (R : Set E) : Set (ℕ → E) := Set.pi Set.univ fun _ ↦ R

/--
Mazur asks whether the obvious estimates of the class of `R^ω` are sharp; the first step:
(a) if `R ⊆ E` is an `F_σ` set but not closed, is `R^ω` an `F_σδ` set but not an `F_σ` set? (The
problem continues with the higher classes and asks to investigate compact spaces and spaces of type
`(B)` and `(F)`.)

The commentary of the 2015 edition proves this for compact `E` and lists the general questions as
unknown. Step (a) in fact holds in every metric space, by a small extension of the argument of the
commentary: work inside `K^ω`, where `K` is a sequence in `R` together with its limit outside `R`.
Proved in `Funktor/Open/P80/Main.lean` (`Funktor.Open.P80.main`); not reviewed by a human. The later
steps of the problem (higher classes) are not formalised: for separable complete `E` the steps that
concern `R^ω` follow from the theorem of A. Louveau and J. Saint Raymond (Trans. Amer. Math. Soc. 304
(1987), 431–467), which postdates the commentary; non-separable `E` and the steps that involve `R̃`
are not settled here.
-/
@[category research solved, AMS 28 54]
theorem scottish_book_80.parts.a (E : Type) [MetricSpace E] [CompleteSpace E] (R : Set E)
    (h1 : R ∈ F 1) (h0 : R ∉ F 0) : seqs R ∈ F 2 ∧ seqs R ∉ F 1 := by
  sorry

/-- Step (a) for compact `E`: positive (commentary of the 2015 edition: an `F_σ` subset of a compact
space is a countable union of compact sets, and a covering of `R^ω` by countably many closed sets
leads to a contradiction coordinate by coordinate). -/
@[category research solved, AMS 28 54]
theorem scottish_book_80.variants.compact (E : Type) [MetricSpace E] [CompactSpace E] (R : Set E)
    (h1 : R ∈ F 1) (h0 : R ∉ F 0) : seqs R ∈ F 2 ∧ seqs R ∉ F 1 := by
  sorry

/-- `R̃` in the literal reading of the English editions: the sequences of elements of `R` that are
equal to a fixed element `r₀` from some index on. -/
def finSeqs {E : Type*} (R : Set E) (r₀ : E) : Set (ℕ → E) :=
  {x | (∀ n, x n ∈ R) ∧ ∃ N, ∀ n ≥ N, x n = r₀}

/-- The second step of the problem says: if `R` is an `F_σδ` set but not an `F_σ` set, then `R̃` is
an `F_σδσ` set but not an `F_σδ` set. With the literal reading of `R̃` (`finSeqs`) this fails for a
trivial reason: `R̃` is the intersection of `R^ω` with the `F_σ` set of sequences that are eventually
`r₀`, so `R̃` is an `F_σδ` set whenever `R` is. The intended definition of `R̃` is therefore probably
different (for instance "`rₙ ∈ R` from some index on"); to be checked against the manuscript.
Proved in `Funktor/Open/P80/Main.lean`. -/
@[category research solved, AMS 28 54]
theorem scottish_book_80.variants.b_literal (E : Type) [MetricSpace E] [CompleteSpace E]
    (R : Set E) (r₀ : E) (h2 : R ∈ F 2) : finSeqs R r₀ ∈ F 2 := by
  sorry

end ScottishBook80
