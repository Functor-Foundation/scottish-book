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
# Scottish Book Problem 136 (S. Eilenberg)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 136 and its addendum
  (Kolmogorov's example).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 238 (the remark that R. Baer
  obtained partial results, and the addendum; no further commentary).
- [Ko37] A. Kolmogoroff, *Über offene Abbildungen*, Ann. of Math. (2) 38 (1937), 36–38: a continuous
  open mapping which raises the dimension from `1` to `2`. DOI 10.2307/1968507.

Modelling choices. "Interior mapping" (open sets go to open sets) is read as a continuous open
mapping; without continuity the question is not about topology. Dimension is Lebesgue covering
dimension (`HasLebesgueCoveringDimensionLE`), which for compact metric spaces agrees with the
inductive dimensions. Kolmogorov's spaces are compact metric spaces, so the spaces are required to
be compact and metrizable (this only strengthens the existential statement). "Increase the
dimension" is read as: the image has larger dimension than the domain.
-/

@[expose] public section

namespace ScottishBook136

/--
Can an interior mapping (open sets go to open sets) increase the dimension?

Yes: Kolmogorov [Ko37] (addendum in LA-6832) gave a continuous open mapping of a compact metric space
onto a compact metric space which raises the dimension from `1` to `2`.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_136 :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧
      CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧
      ∃ f : X → Y, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧
        ∃ n : ℕ, HasLebesgueCoveringDimensionLE X n ∧ ¬ HasLebesgueCoveringDimensionLE Y n := by
  sorry

/-- Kolmogorov's example [Ko37]: from dimension `1` onto dimension `2`. -/
@[category research solved, AMS 54]
theorem scottish_book_136.variants.kolmogorov :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧
      CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧
      ∃ f : X → Y, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧
        HasLebesgueCoveringDimensionEq X 1 ∧ HasLebesgueCoveringDimensionEq Y 2 := by
  sorry

/-- Sanity check: a one-point space has covering dimension at most `0`. -/
@[category test, AMS 54]
theorem hasLebesgueCoveringDimensionLE_unit : HasLebesgueCoveringDimensionLE Unit 0 := by
  intro 𝓤 _ _ hcov
  obtain ⟨U, hU, hu⟩ : ∃ U ∈ 𝓤, () ∈ U := by
    have : () ∈ ⋃₀ 𝓤 := hcov ▸ Set.mem_univ _
    simpa using this
  refine ⟨{U}, Set.finite_singleton _, ?_, ?_, ?_, ?_⟩
  · simp only [Set.mem_singleton_iff, forall_eq]
    exact isOpen_discrete U
  · ext x; simp [hu]
  · simp only [Set.mem_singleton_iff, forall_eq]; exact ⟨U, hU, le_rfl⟩
  · intro x
    refine (Set.encard_le_encard (Set.sep_subset _ _)).trans ?_
    simp

/-- Sanity check: the unit interval does not have covering dimension `0` (it is connected), so the
definition is not trivially satisfied. -/
@[category test, AMS 54]
theorem not_hasLebesgueCoveringDimensionLE_unitInterval :
    ¬ HasLebesgueCoveringDimensionLE unitInterval 0 := by
  intro h
  obtain ⟨𝓥, h𝓥f, h𝓥o, h𝓥c, h𝓥r, h𝓥d⟩ := h {{x | x < 1}, {x | 0 < x}}
    (by simp [Set.finite_insert]) (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨isOpen_lt continuous_id continuous_const, isOpen_lt continuous_const continuous_id⟩)
    (by
      ext x
      simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      by_contra hx
      push Not at hx
      have h1 : (x : ℝ) = 1 := le_antisymm x.2.2 (by exact_mod_cast hx.1)
      have h0 : (x : ℝ) = 0 := le_antisymm (by exact_mod_cast hx.2) x.2.1
      linarith)
  -- members of `𝓥` are pairwise disjoint
  have hdisj : ∀ V ∈ 𝓥, ∀ W ∈ 𝓥, ∀ x, x ∈ V → x ∈ W → V = W := by
    intro V hV W hW x hxV hxW
    by_contra hne
    have h2 : ({V, W} : Set (Set unitInterval)) ⊆ {V ∈ 𝓥 | x ∈ V} := by
      intro Z hZ
      rcases hZ with rfl | rfl
      · exact ⟨hV, hxV⟩
      · exact ⟨hW, hxW⟩
    have := (Set.encard_le_encard h2).trans (h𝓥d x)
    rw [Set.encard_pair hne] at this
    norm_num at this
  obtain ⟨V, hV, h0V⟩ : ∃ V ∈ 𝓥, (0 : unitInterval) ∈ V := by
    have : (0 : unitInterval) ∈ ⋃₀ 𝓥 := h𝓥c ▸ Set.mem_univ _
    simpa using this
  -- `V` is clopen, hence everything
  have hVc : IsClosed V := by
    have : Vᶜ = ⋃₀ {W ∈ 𝓥 | W ≠ V} := by
      ext x
      constructor
      · intro hx
        have : x ∈ ⋃₀ 𝓥 := h𝓥c ▸ Set.mem_univ _
        obtain ⟨W, hW, hxW⟩ := this
        exact ⟨W, ⟨hW, fun hWV => hx (hWV ▸ hxW)⟩, hxW⟩
      · rintro ⟨W, ⟨hW, hWV⟩, hxW⟩ hxV
        exact hWV (hdisj W hW V hV x hxW hxV)
    rw [← isOpen_compl_iff, this]
    exact isOpen_sUnion fun W hW => h𝓥o W hW.1
  have hVu : V = Set.univ :=
    (isClopen_iff.mp ⟨hVc, h𝓥o V hV⟩).resolve_left (Set.nonempty_of_mem h0V).ne_empty
  obtain ⟨U, hU, hVU⟩ := h𝓥r V hV
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl
  · have : (1 : unitInterval) ∈ V := hVu ▸ Set.mem_univ _
    exact lt_irrefl (1 : unitInterval) (hVU this)
  · exact lt_irrefl (0 : unitInterval) (hVU h0V)

end ScottishBook136
