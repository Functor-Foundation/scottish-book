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
# Scottish Book Problem 40 (Banach, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 40 and its
  commentary (p. 114).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 40 (dated
  July 26, 1935).
- [Ma82] R. D. Mauldin, *Projective well-orderings and extensions of Lebesgue measure*, Colloq.
  Math. 46 (1982), no. 2, 185–188.
- [So70] R. M. Solovay, *A model of set theory in which every set of reals is Lebesgue measurable*,
  Ann. of Math. (2) 92 (1970), 1–56.
- [Ma77] D. A. Martin, *Descriptive set theory: projective sets*, in J. Barwise (ed.), *Handbook of
  Mathematical Logic*, Stud. Logic Found. Math. 90, North-Holland (1977), 783–815.
- [Ad59] J. W. Addison, *Some consequences of the axiom of constructibility*, Fund. Math. 46
  (1959), 337–357.
-/

@[expose] public section

open Set MeasureTheory Function
open scoped ENNReal

namespace ScottishBook40

/-- A *Banach–Ulam measure*: a function on sets of reals which, on the projective subsets of the
interval `(0, 1)`, is countably additive (whenever the union is again projective: the projective
sets are a Boolean algebra, not a σ-algebra), agrees with Lebesgue measure on Borel sets and gives
congruent sets the same measure. Congruence on the line is an isometry `g : ℝ → ℝ`. -/
def IsBanachUlamMeasure (μ : Set ℝ → ℝ≥0∞) : Prop :=
  (∀ A : ℕ → Set ℝ, (∀ k, A k ⊆ Ioo 0 1) → (∀ k, IsProjective (A k)) →
      Pairwise (Disjoint on A) → IsProjective (⋃ k, A k) → μ (⋃ k, A k) = ∑' k, μ (A k)) ∧
  (∀ A ⊆ Ioo (0 : ℝ) 1, MeasurableSet A → μ A = volume A) ∧
  (∀ A B : Set ℝ, A ⊆ Ioo 0 1 → B ⊆ Ioo 0 1 → IsProjective A → IsProjective B →
      ∀ g : ℝ → ℝ, Isometry g → g '' A = B → μ A = μ B)

/-- There is a projective well-ordering of the reals of order type `ω₁`: a well-order of `ℝ`, of
order type the first uncountable ordinal, whose graph is a projective subset of the plane. This
holds under Gödel's axiom of constructibility `V = L`, where the canonical well-ordering of the
reals is even `Σ¹₂` (Gödel 1938; [Ad59]). It implies the continuum hypothesis
(`continuum_eq_aleph_one`). -/
def ProjectiveWellOrderOmegaOne : Prop :=
  ∃ (r : ℝ → ℝ → Prop) (_ : IsWellOrder ℝ r),
    Ordinal.type r = (Cardinal.aleph 1).ord ∧ IsProjective {p : ℝ × ℝ | r p.1 p.2}

/--
Can one define a completely additive measure on all the projective sets in the interval `(0, 1)`
which coincides with Lebesgue measure on Borel sets, with the additional requirement that congruent
sets have equal measure?

The question as asked depends on the axioms of set theory (Mauldin 2015, p. 114). If there is a
projective well-ordering of the reals of type `ω₁` (which is the case under `V = L`), then there is
no countably additive measure on the projective sets extending Lebesgue measure [Ma82], even without
the congruence requirement. On the other hand, if every projective set is Lebesgue measurable, which
holds under projective determinacy [Ma77] and in Solovay's ZFC model [So70] (the Lévy collapse of
an inaccessible cardinal, where every set of reals definable from a countable sequence of
ordinals is measurable), Lebesgue measure itself answers the question positively
(`variants.of_nullMeasurableSet`). The main statement is the direction that is a theorem of ZFC:
Mauldin's theorem, under its hypothesis. The question without hypotheses is recorded as
`variants.unconditional`; the forcing and large-cardinal arguments are not formalized. A proof of
`scottish_book_40` by an Ulam matrix of projective sets (the congruence requirement is not needed)
is in `Funktor/ScottishBook40.lean`.

The problem also asks, "in particular", about the ring of sets that Banach and Ulam denote `P(A)`;
that part is not recorded, since we could not determine which class of sets the notation refers to
(LA-6832 glosses it as "(projective)", which suggests that it adds nothing to the main question).
-/
@[category research solved, AMS 3 28]
theorem scottish_book_40 :
    ProjectiveWellOrderOmegaOne → ¬ ∃ μ : Set ℝ → ℝ≥0∞, IsBanachUlamMeasure μ := by
  sorry

/-- The question of Problem 40 without extra hypotheses: is there a Banach–Ulam measure?

This statement is **not decided by ZFC** (if ZFC with an inaccessible cardinal is consistent): it
fails under `V = L` (by Gödel's `Σ¹₂` well-ordering of the reals together with `scottish_book_40`;
the first step is not formalized) and holds whenever all projective sets are Lebesgue
measurable (`variants.of_nullMeasurableSet`), which holds in Solovay's ZFC model [So70], built
from an inaccessible cardinal. The category records that the problem is settled (by these
results), not that this statement is decided in ZFC; the repository has no separate category for
independent statements. -/
@[category research solved, question, AMS 3 28]
theorem scottish_book_40.variants.unconditional :
    ∃ μ : Set ℝ → ℝ≥0∞, IsBanachUlamMeasure μ := by
  sorry

/-- Under the same hypothesis, neither the congruence requirement nor agreement with Lebesgue
measure is needed: no function on the projective subsets of `(0, 1)`, countably additive in the
sense of `IsBanachUlamMeasure`, gives `(0, 1)` measure `1` and vanishes on countable sets. (After
rescaling, `1` may be any finite positive value; finiteness is essential: `∞` on uncountable sets
and `0` on countable ones is countably additive.) -/
@[category research solved, AMS 3 28]
theorem scottish_book_40.variants.diffuse :
    ProjectiveWellOrderOmegaOne → ¬ ∃ μ : Set ℝ → ℝ≥0∞,
      (∀ A : ℕ → Set ℝ, (∀ k, A k ⊆ Ioo 0 1) → (∀ k, IsProjective (A k)) →
        Pairwise (Disjoint on A) → IsProjective (⋃ k, A k) → μ (⋃ k, A k) = ∑' k, μ (A k)) ∧
      μ (Ioo 0 1) = 1 ∧ ∀ C ⊆ Ioo (0 : ℝ) 1, C.Countable → μ C = 0 := by
  sorry

/-- If every projective set of reals is Lebesgue measurable, then Lebesgue (outer) measure is a
Banach–Ulam measure. -/
@[category research solved, AMS 3 28]
theorem scottish_book_40.variants.of_nullMeasurableSet :
    (∀ s : Set ℝ, IsProjective s → NullMeasurableSet s volume) →
      ∃ μ : Set ℝ → ℝ≥0∞, IsBanachUlamMeasure μ := by
  sorry

/- ## Tests -/

/-- Lebesgue measure has the last two properties of a Banach–Ulam measure on all sets: it agrees
with itself on Borel sets and is invariant under isometries of the line (via `μH[1] = volume`). -/
@[category test, AMS 28]
theorem volume_isometry_invariant (A : Set ℝ) (g : ℝ → ℝ) (hg : Isometry g) :
    volume (g '' A) = volume A := by
  rw [← hausdorffMeasure_real, hg.hausdorffMeasure_image (Or.inl zero_le_one)]

/-- The interval `(0, 1)` is projective (every open set is). -/
@[category test, AMS 28]
theorem isProjective_Ioo : IsProjective (Ioo (0 : ℝ) 1) :=
  isOpen_Ioo.isProjective

/-- Borel sets of the plane are projective. (That the hypothesis `ProjectiveWellOrderOmegaOne` is
consistent, since it holds under `V = L`, is a metamathematical fact that this test does not
check.) -/
@[category test, AMS 28]
theorem isProjective_of_measurableSet {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    IsProjective s :=
  hs.isProjective

/-- The hypothesis `ProjectiveWellOrderOmegaOne` implies the continuum hypothesis (a well-order of
`ℝ` of type `ω₁` has `ℵ₁` elements), so it is a genuine extra axiom, not a theorem of ZFC. -/
@[category test, AMS 3]
theorem continuum_eq_aleph_one (h : ProjectiveWellOrderOmegaOne) :
    Cardinal.mk ℝ = Cardinal.aleph 1 := by
  obtain ⟨r, _, hr, -⟩ := h
  rw [← Ordinal.card_type r, hr, Cardinal.card_ord]

end ScottishBook40
