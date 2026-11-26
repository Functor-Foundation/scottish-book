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
# Scottish Book Problem 63 (Mazur, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 63 and
  J. Mycielski's commentary (p. 145).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 63.
- [Dl60] V. Dlab, *On a problem of Mazur and Ulam about irreducible generating systems in groups*,
  Colloq. Math. 7 (1960), no. 2, 171–176, doi:10.4064/cm-7-2-171-176 (the Book's commentary gives
  the year 1959).
- [Rů10] P. Růžička, *Abelian groups with a minimal generating set*, Quaest. Math. 33 (2010),
  no. 2, 147–159, doi:10.2989/16073606.2010.490991.
-/

@[expose] public section

namespace ScottishBook63

/-- A base of a group: a generating set no proper subset of which generates the group. -/
def IsBase {G : Type*} [Group G] (E : Set G) : Prop :=
  Subgroup.closure E = ⊤ ∧ ∀ E' ⊂ E, Subgroup.closure E' ≠ ⊤

/--
If a group `G` has a base, does every subgroup `H` of `G` have a base?

No: as J. Mycielski's commentary (1981 edition) records, Dlab [Dl60] gave several groups with a
minimal set of generators having subgroups without one. We state it for a subgroup `H` viewed as
a group in its own right (equivalent to asking for a minimal generating set of `H` inside `G`).
-/
@[category research solved, question, AMS 20]
theorem scottish_book_63 :
    ¬ ∀ (G : Type) [Group G], (∃ E : Set G, IsBase E) →
      ∀ H : Subgroup G, ∃ E : Set H, IsBase E := by
  sorry

/--
The answer stays negative for abelian groups: `ℤ^(ℕ) ⊕ ℚ` has the base `{(2 eᵢ, qᵢ), (3 eᵢ, qᵢ)}`
for an enumeration `q` of `ℚ`, while its subgroup `ℚ` has no base ([Rů10], where the class of
abelian groups with a minimal generating set is shown not to be closed under subgroups).
-/
@[category research solved, AMS 20]
theorem scottish_book_63.variants.abelian :
    ¬ ∀ (G : Type) [CommGroup G], (∃ E : Set G, IsBase E) →
      ∀ H : Subgroup G, ∃ E : Set H, IsBase E := by
  sorry

end ScottishBook63
