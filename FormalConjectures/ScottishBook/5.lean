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
# Scottish Book Problem 5 (S. Mazur)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 5 and Mazur's
  addendum (22 July 1935).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 55–57 (commentary by
  R. C. Buck: the problem remains unsolved).
- [KO07] M. K. Khan, C. Orhan, *Matrix characterization of A-statistical convergence*,
  J. Math. Anal. Appl. 335 (2007), 406–417, Theorem 2.2.
- [FT19] R. Filipów, J. Tryba, *Ideal convergence versus matrix summability*, Studia Math. 245
  (2019), 101–127.
- [Le24] P. Leonetti, *Core equality of real sequences*, arXiv:2401.01136.
-/

@[expose] public section

namespace ScottishBook5

open Filter Topology

/-- `S ⊆ ℕ` has natural density `1`. -/
def HasDensityOne (S : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((S ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 1)

/-- `x` is asymptotically convergent to `L`: it converges to `L` along a set of density `1`. -/
def AsymptoticallyConverges (x : ℕ → ℝ) (L : ℝ) : Prop :=
  ∃ S : Set ℕ, HasDensityOne S ∧ Tendsto x (atTop ⊓ 𝓟 S) (𝓝 L)

/-- The matrix method `A = (aᵢₖ)` sums `x` to `L`: every row series converges and
`∑ₖ aᵢₖ xₖ → L` as `i → ∞`.

In `ℝ`, `Summable` is unconditional (equivalently absolute) convergence, while classical Toeplitz
methods only ask for ordinary convergence of the row series. For the statements below this makes no
difference: a row summing every null sequence is absolutely summable, and the proof of
`variants.all_sequences` only uses that the terms of a convergent row series tend to `0`. -/
def MatrixSums (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ i, Summable fun k ↦ A i k * x k) ∧ Tendsto (fun i ↦ ∑' k, A i k * x k) atTop (𝓝 L)

/--
Mazur's theorem in the statement of the problem: on the domain of all sequences, asymptotic
convergence is not equivalent to any matrix (Toeplitz) method.
-/
@[category research solved, AMS 40]
theorem scottish_book_5.variants.all_sequences :
    ¬ ∃ A : ℕ → ℕ → ℝ, ∀ x L, MatrixSums A x L ↔ AsymptoticallyConverges x L := by
  sorry

/--
How is it on the domain of bounded sequences: is there a matrix (Toeplitz) method that sums a
bounded sequence to `L` exactly when it is asymptotically convergent to `L`?

Answered positively by Khan and Orhan [KO07, Theorem 2.2], as reported by Filipów and Tryba
[FT19] (their zbMATH review, Zbl 1418.40004) and by Leonetti [Le24, Section 2]; asymptotic
convergence is what is now called statistical convergence. Buck's commentary (1981, repeated in
the 2015 edition) calls the problem unsolved; this is out of date. We have not read [KO07], so the
agreement of its notion of matrix summability with `MatrixSums` is not checked here.

Mazur's addendum (2) would give the negative answer: a method as asked for sums every convergent
sequence to its limit, and (2) then gives a set of density `1` along which every bounded summable
sequence converges, which fails for the indicator of a sparse subset of that set. According to the
review of [FT19], one of the results announced by Mazur in the Scottish Book is not correct; see
`scottish_book_5.variants.permanent` and `scottish_book_5.variants.addendum_two_false`.
-/
@[category research solved, question, AMS 40]
theorem scottish_book_5 :
    ∃ A : ℕ → ℕ → ℝ, ∀ x : ℕ → ℝ, BddAbove (Set.range fun n ↦ |x n|) →
      ∀ L, MatrixSums A x L ↔ AsymptoticallyConverges x L := by
  sorry

/--
The positive answer with a permanent (regular) method: there is a matrix method that sums every
convergent sequence to its limit and sums a bounded sequence to `L` exactly when it is
asymptotically convergent to `L`.

Mazur's addendum (LA-6832, Ad 5) concludes from his theorem (2) that a permanent method summing
all bounded asymptotically convergent sequences must also sum some other bounded sequences; this
variant shows that the conclusion is false. Permanence is automatic for any method as in
`scottish_book_5` (a convergent sequence is bounded and asymptotically convergent to its limit), so
this variant is equivalent to the main statement; it records the refutation explicitly.
-/
@[category research solved, AMS 40]
theorem scottish_book_5.variants.permanent :
    ∃ A : ℕ → ℕ → ℝ, (∀ x L, Tendsto x atTop (𝓝 L) → MatrixSums A x L) ∧
      ∀ x : ℕ → ℝ, BddAbove (Set.range fun n ↦ |x n|) →
        ∀ L, MatrixSums A x L ↔ AsymptoticallyConverges x L := by
  sorry

/--
Mazur's addendum (2), in our reading, is false. The addendum states: if a method `(aᵢₖ)` sums all
convergent sequences and every bounded sequence it sums is asymptotically convergent, then there
is an increasing sequence of integers `(kₙ)` of density `1` such that `(x_{kₙ})` converges for
every bounded sequence `x` summed by the method. We read the sequence `(kₙ)` as a set `S` of
density `1` and convergence of `(x_{kₙ})` as convergence of `x` along `S`. Our hypotheses are
stronger than Mazur's (we ask the method to sum each convergent sequence to its limit, and a bounded
sequence summed to `L` to be asymptotically convergent to `L`, while in the usage of the time "sums"
only asks the transformed sequence to converge), so the negation refutes (2) as printed a fortiori.
-/
@[category research solved, AMS 40]
theorem scottish_book_5.variants.addendum_two_false :
    ¬ ∀ A : ℕ → ℕ → ℝ, (∀ x L, Tendsto x atTop (𝓝 L) → MatrixSums A x L) →
      (∀ x : ℕ → ℝ, BddAbove (Set.range fun n ↦ |x n|) → ∀ L, MatrixSums A x L →
        AsymptoticallyConverges x L) →
      ∃ S : Set ℕ, HasDensityOne S ∧ ∀ x : ℕ → ℝ, BddAbove (Set.range fun n ↦ |x n|) →
        ∀ L, MatrixSums A x L → ∃ L', Tendsto x (atTop ⊓ 𝓟 S) (𝓝 L') := by
  sorry

end ScottishBook5
