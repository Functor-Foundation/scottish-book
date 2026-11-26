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
# Scottish Book Problem 47 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 47.
- [No51] M. Nosarzewska, *On a Banach's problem of infinite matrices*, Colloq. Math. 2 (1951),
  194–197.
- [EG74] A. Ehrenfeucht, E. Grzegorek, *On axial maps of direct products. I*, Colloq. Math. 32
  (1974), 1–11.
- [Gr76] E. Grzegorek, *On axial maps of direct products. II*, Colloq. Math. 34 (1976), 145–164.
- [Sz13] M. Szyszkowski, *Axial functions*, in *Traditional and present-day topics in real
  analysis*, Łódź University Press (2013), 253–264.
-/

@[expose] public section

namespace ScottishBook47

/-- An axial permutation of `ℕ × ℕ` moves points only inside rows or only inside columns. -/
def IsAxial (σ : Equiv.Perm (ℕ × ℕ)) : Prop :=
  (∀ p, (σ p).1 = p.1) ∨ (∀ p, (σ p).2 = p.2)

/--
Can every permutation of an infinite matrix `(aᵢₖ)` be obtained by composing finitely many
permutations each of which carries rows into rows or columns into columns?

Answered affirmatively by Nosarzewska [No51]: five axial permutations suffice. Ehrenfeucht and
Grzegorek [EG74, Gr76]: four suffice and three do not (`variants.four`); see also the survey [Sz13].
`IsAxial` moves points only inside rows (or only inside columns). Banach's factors may also permute
the rows (or the columns), but such a factor is a product of two `IsAxial` ones, so the question
without a bound on the number of factors is the same.
-/
@[category research solved, question, AMS 5 20]
theorem scottish_book_47 (σ : Equiv.Perm (ℕ × ℕ)) :
    ∃ l : List (Equiv.Perm (ℕ × ℕ)), (∀ τ ∈ l, IsAxial τ) ∧ l.prod = σ := by
  sorry

/-- Four axial permutations always suffice, three do not [EG74, Gr76]. -/
@[category research solved, AMS 5 20]
theorem scottish_book_47.variants.four :
    (∀ σ : Equiv.Perm (ℕ × ℕ), ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length ≤ 4 ∧
      (∀ τ ∈ l, IsAxial τ) ∧ l.prod = σ) ∧
    ¬ (∀ σ : Equiv.Perm (ℕ × ℕ), ∃ l : List (Equiv.Perm (ℕ × ℕ)), l.length ≤ 3 ∧
      (∀ τ ∈ l, IsAxial τ) ∧ l.prod = σ) := by
  sorry

end ScottishBook47
