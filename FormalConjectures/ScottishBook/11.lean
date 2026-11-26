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
# Scottish Book Problem 11 (Banach, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 11.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 11,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).

The entry reads: "Assume that there is a measure defined in the space of all integers. This
measure is finitely additive and any single point has measure zero. Let us extend this measure to
product spaces over the set of integers (finite or infinite products) in such a way that the
measure of a subproduct equals the numerical product of the measures of its projections.
(a) Is the set of all sequences convergent to infinity measurable? (b) Is the set of all pairs
$(x, y)$ where $x, y$ are relatively prime measurable? (c) Theorem (Schreier): the set of all
pairs $(x, y)$ where $x < y$ is nonmeasurable. Remark: a set is not measurable if a measure can be
defined in it in at least two different ways and still satisfy the conditions above."

We formalise the two-fold product (parts (b) and (c)). We take the measure to be defined on all
sets of natural numbers and normalised to total mass $1$. Part (a), about infinite products, is
not formalised here.
-/

@[expose] public section

namespace ScottishBook11

/-- A finitely additive probability measure defined on all subsets of `α`. -/
structure FinAddMeasure (α : Type) where
  /-- The measure of a set. -/
  toFun : Set α → ℝ
  nonneg' : ∀ s, 0 ≤ toFun s
  univ' : toFun Set.univ = 1
  union' : ∀ s t, Disjoint s t → toFun (s ∪ t) = toFun s + toFun t

instance {α : Type} : CoeFun (FinAddMeasure α) (fun _ ↦ Set α → ℝ) := ⟨FinAddMeasure.toFun⟩

/-- `μ` is an extension of `m` to the product `ℕ × ℕ`: the measure of a product set
$A \times B$ is the product of the measures of $A$ and $B$. -/
def IsProductExtension (m : FinAddMeasure ℕ) (μ : FinAddMeasure (ℕ × ℕ)) : Prop :=
  ∀ A B : Set ℕ, μ (A ×ˢ B) = m A * m B

/-- A set of pairs is measurable (with respect to `m`) if all product extensions of `m` assign
the same value to it, following the Remark in [Ul77]. -/
def IsMeasurable (m : FinAddMeasure ℕ) (E : Set (ℕ × ℕ)) : Prop :=
  ∀ μ μ' : FinAddMeasure (ℕ × ℕ), IsProductExtension m μ → IsProductExtension m μ' → μ E = μ' E

/-- The set of pairs of relatively prime natural numbers. -/
def coprimePairs : Set (ℕ × ℕ) := {p | Nat.Coprime p.1 p.2}

/--
Part (b): is the set of all pairs $(x, y)$ of relatively prime numbers measurable?

The answer depends on the measure. There is a finitely additive measure vanishing on points for
which the set is not measurable (this theorem), and another one for which it is measurable
(`scottish_book_11.variants.b_measurable`). Both are $0$-$1$ measures coming from nonprincipal
ultrafilters: one containing the set of primes, the other containing the set of even numbers.
Proved in `Funktor/Open/P11/Main.lean`. This is a known answer: the solution printed in the
second edition of the Scottish Book (Mauldin 2015, pp. 63-65) shows that (a) fails and that (b)
depends on the measure.
-/
@[category research solved, question, AMS 11 28]
theorem scottish_book_11.parts.b :
    ¬ ∀ m : FinAddMeasure ℕ, (∀ n, m {n} = 0) → IsMeasurable m coprimePairs := by
  sorry

/-- Part (b), the other half: for some finitely additive measure vanishing on points (and
admitting a product extension) the set of pairs of relatively prime numbers is measurable. -/
@[category research solved, AMS 11 28]
theorem scottish_book_11.variants.b_measurable :
    ∃ m : FinAddMeasure ℕ, (∀ n, m {n} = 0) ∧ (∃ μ, IsProductExtension m μ) ∧
      IsMeasurable m coprimePairs := by
  sorry

/-- Part (c), Schreier's theorem as stated in the entry: the set of all pairs $(x, y)$ with
$x < y$ is nonmeasurable. -/
@[category research solved, AMS 28]
theorem scottish_book_11.parts.c :
    ∀ m : FinAddMeasure ℕ, (∀ n, m {n} = 0) → ¬ IsMeasurable m {p : ℕ × ℕ | p.1 < p.2} := by
  sorry

end ScottishBook11
