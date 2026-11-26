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
import FormalConjectures.ScottishBook.«58»
import Funktor.Open.P58.RealLine

/-!
# Scottish Book Problem 58 (Ruziewicz), part (a) for `N = 3`

There are sets of reals `A p B p C` and `A p A₁ p A₂ p A₃ p C`, where `p` is the covering relation
of Fréchet's dimension types: `main`.

The sets are the images in the line of the spaces `AA`, `(Σ G2) ⊕ H3`, `AA ⊕ H3` and `AA ⊕ G4`,
`AA ⊕ G5`, `AA ⊕ H1` of `Funktor/Open/P58/Spaces.lean`. The transfer from abstract spaces to sets of
reals is `precedes_range`: the dimension type of the image of an embedding is that of its domain,
and every set of reals below the image is homeomorphic to a subspace of the domain.
-/

namespace Funktor.Open.P58

open ScottishBook58 Set Topology

section transfer

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℝ} {g : Y → ℝ}

/-- The images of two embeddings into the line compare as their domains do. -/
theorem embeds_range_iff (hf : IsEmbedding f) (hg : IsEmbedding g) :
    Embeds (range f) (range g) ↔ X ≼ Y := by
  constructor
  · intro h
    have h' : range f ≼ range g := h
    exact ((Emb.of_homeomorph hf.toHomeomorph).trans h').trans (emb_of_range hg)
  · intro h
    have h' : range f ≼ range g :=
      ((emb_of_range hf).trans h).trans (Emb.of_homeomorph hg.toHomeomorph)
    exact h'

/-- A covering relation between spaces gives the relation "precedes" between their images in the
line. -/
theorem precedes_range (hf : IsEmbedding f) (hg : IsEmbedding g) (h1 : X ≼ Y) (h2 : ¬ (Y ≼ X))
    (hc : ∀ S : Set Y, X ≼ S → (S ≼ X) ∨ (Y ≼ S)) : Precedes (range f) (range g) := by
  refine ⟨⟨(embeds_range_iff hf hg).mpr h1, fun h ↦ h2 ((embeds_range_iff hg hf).mp h)⟩, ?_⟩
  rintro ⟨E, ⟨hAE, hEA⟩, ⟨hEB, hBE⟩⟩
  have hAE' : range f ≼ E := hAE
  have hEB' : E ≼ range g := hEB
  obtain ⟨φ, hφ⟩ : E ≼ Y := hEB'.trans (emb_of_range hg)
  have hXS : X ≼ range φ :=
    ((Emb.of_homeomorph hf.toHomeomorph).trans hAE').trans (Emb.of_homeomorph hφ.toHomeomorph)
  rcases hc (range φ) hXS with h | h
  · have h' : E ≼ range f :=
      ((Emb.of_homeomorph hφ.toHomeomorph).trans h).trans (Emb.of_homeomorph hf.toHomeomorph)
    exact hEA h'
  · have h' : range g ≼ E := ((emb_of_range hg).trans h).trans (emb_of_range hφ)
    exact hBE h'

end transfer

/-- Scottish Book Problem 58, part (a) for `N = 3`. -/
theorem main : type_of% @scottish_book_58.variants.three := by
  obtain ⟨fA, hA⟩ := AA_emb_real
  obtain ⟨fB, hB⟩ : (Σ _ : ℕ, G2) ⊕ H3 ≼ ℝ :=
    sum_emb_real (sigma_emb_real fun _ ↦ G2_emb_real) H3_emb_real
  obtain ⟨fC, hC⟩ : AA ⊕ H3 ≼ ℝ := sum_emb_real AA_emb_real H3_emb_real
  obtain ⟨f1, h1⟩ : AA ⊕ G4 ≼ ℝ := sum_emb_real AA_emb_real G4_emb_real
  obtain ⟨f2, h2⟩ : AA ⊕ G5 ≼ ℝ := sum_emb_real AA_emb_real G5_emb_real
  obtain ⟨f3, h3⟩ : AA ⊕ H1 ≼ ℝ := sum_emb_real AA_emb_real H1_emb_real
  have hAB : Precedes (range fA) (range fB) :=
    precedes_range hA hB AA_emb_B (fun h ↦ not_H3_emb_AA (emb_inr.trans h)) cover_AA_B
  have hBC : Precedes (range fB) (range fC) :=
    precedes_range hB hC B_emb_AA_H3 not_AA_H3_emb cover_B_C
  have hA1 : Precedes (range fA) (range f1) :=
    precedes_range hA h1 AA_emb_G4 (fun h ↦ not_G4_emb_AA (emb_inr.trans h)) cover_AA_G4
  have h12 : Precedes (range f1) (range f2) :=
    precedes_range h1 h2 AA_G4_emb_AA_G5 (fun h ↦ not_G5_emb_AA_G4 (emb_inr.trans h)) cover_G4_G5
  have h23 : Precedes (range f2) (range f3) :=
    precedes_range h2 h3 AA_G5_emb_AA_H1 (fun h ↦ not_H1_emb_AA_G5 (emb_inr.trans h)) cover_G5_H1
  have h3C : Precedes (range f3) (range fC) :=
    precedes_range h3 hC AA_H1_emb_AA_H3 (fun h ↦ not_H3_emb_AA_H1 (emb_inr.trans h)) cover_H1_H3
  refine ⟨range fA, range fB, range fC, ![range fA, range f1, range f2, range f3, range fC],
    hAB, hBC, rfl, rfl, fun i ↦ ?_⟩
  fin_cases i
  · exact hA1
  · exact h12
  · exact h23
  · exact h3C

end Funktor.Open.P58
