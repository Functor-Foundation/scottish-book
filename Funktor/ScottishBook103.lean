/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«103»

/-!
# Scottish Book Problem 103: the literal reading

Proof of `ScottishBook103.scottish_book_103`. If `S` contained an injective image of every
locally compact group, it would contain one of the discrete free group on `Set S`, giving an
injection `Set S → S`, which contradicts Cantor's theorem. Neither separability nor the topology
of `S` plays a role.
-/

open ScottishBook103

namespace Funktor.ScottishBook103

/-- Scottish Book Problem 103 (Schreier, Ulam), literal reading: the negative answer. -/
theorem scottish_book_103 :
    ¬ ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S)
      (_ : TopologicalSpace.SeparableSpace S),
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [LocallyCompactSpace G],
        ∃ f : G →* S, Function.Injective f ∧ Continuous f := by
  rintro ⟨S, _, _, _, _, H⟩
  let _ : TopologicalSpace (FreeGroup (Set S)) := ⊥
  have : DiscreteTopology (FreeGroup (Set S)) := ⟨rfl⟩
  obtain ⟨f, hf, -⟩ := H (FreeGroup (Set S))
  exact Function.cantor_injective (f ∘ FreeGroup.of) (hf.comp FreeGroup.of_injective)

example : type_of% scottish_book_103 = type_of% _root_.ScottishBook103.scottish_book_103 := rfl

/-- Scottish Book Problem 103, variant `compact`: no locally compact group contains an injective
image of every compact Hausdorff group. The compact group `S → ℤ/2` already has too many elements;
as in the literal reading, the topology of `S` plays no role. -/
theorem scottish_book_103_variants_compact :
    ¬ ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S)
      (_ : LocallyCompactSpace S),
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [CompactSpace G],
        ∃ f : G →* S, Function.Injective f := by
  rintro ⟨S, _, _, _, _, H⟩
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  obtain ⟨f, hf⟩ := H (S → Multiplicative (ZMod 2))
  classical
  let c : Set S → S → Multiplicative (ZMod 2) :=
    fun s x ↦ if x ∈ s then Multiplicative.ofAdd 1 else 1
  have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have hc : Function.Injective c := by
    intro s t hst
    ext x
    have := congr_fun hst x
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp only [c, hs, ht, if_true, if_false] at this
    · exact iff_of_true hs ht
    · exact absurd this h01
    · exact absurd this.symm h01
    · exact iff_of_false hs ht
  exact Function.cantor_injective (f ∘ c) (hf.comp hc)

example : type_of% scottish_book_103_variants_compact =
    type_of% ScottishBook103.scottish_book_103.variants.compact := rfl

end Funktor.ScottishBook103
