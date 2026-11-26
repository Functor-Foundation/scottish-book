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
# Scottish Book entry 192 (B. Knaster, E. Szpilrajn)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 192 (Lwów, May 1941).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, arXiv:2603.27867, Problem 192 (the results of
  Vishik and Lyantse, and of Szpilrajn, mentioned in the remarks).

The entry's remark spells the names "B. Lance and M. Wiszik" (Polish transliteration); these are
Lyantse and Vishik, as in [DSZ26].
-/

@[expose] public section

namespace ScottishBook192

variable (X : Type*) [TopologicalSpace X]

/-- Property (S) (Suslin): every family of pairwise disjoint open sets is at most countable. -/
def PropS : Prop :=
  ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → F.PairwiseDisjoint id → F.Countable

/-- Property (K) (Knaster): every uncountable family of open sets contains an uncountable subfamily
of pairwise intersecting sets. -/
def PropK : Prop :=
  ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → ¬ F.Countable →
    ∃ G ⊆ F, ¬ G.Countable ∧ ∀ U ∈ G, ∀ V ∈ G, (U ∩ V).Nonempty

/--
Remark (5) of the entry: Szpilrajn proved (May 1941) that property (K) is preserved by Cartesian
products (we state two factors).

The two problems of the entry (is there a space with (S) and without (K)? is (S) preserved by
products of two spaces?) are not stated: according to the commentary (Mauldin 2015, p. 280)
both answers are independent of ZFC, and an independence statement is outside what this edition
formalises.
-/
@[category research solved, AMS 54]
theorem scottish_book_192.variants.knaster_prod (Y : Type*) [TopologicalSpace Y] :
    PropK X → PropK Y → PropK (X × Y) := by
  sorry

/-- Remark (5) of the entry: Lyantse and Vishik ("Lance and Wiszik") verified that if one space
has (S) and another has (K), their product has (S). -/
@[category research solved, AMS 54]
theorem scottish_book_192.variants.suslin_prod_knaster (Y : Type*) [TopologicalSpace Y] :
    PropS X → PropK Y → PropS (X × Y) := by
  sorry

end ScottishBook192
