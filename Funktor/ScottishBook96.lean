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
import FormalConjectures.ScottishBook.«96»

/-!
# Scottish Book Problem 96: no compact metrizable topology on `Perm ℕ` with continuous composition

Proof of `ScottishBook96.scottish_book_96`. Suppose such a topology exists and let `τ = (0 1)`.
For pairs `(a, b)` and `σ = swap a b` the sets `S_σ = {g | g τ = σ g}` (permutations conjugating `τ`
to `σ`) are closed (continuity of multiplication, Hausdorff) and cover the group, which is
Baire (compact Hausdorff). So some `S_σ` has an interior point `u`; translating back, there is an
open `V ∋ 1` of permutations commuting with `τ`. The open sets `g V` cover the compact group, so
finitely many suffice, and then `g τ g⁻¹` takes only finitely many values. But the conjugates
`(1 n) τ (1 n)⁻¹ = (0 n)` are infinitely many. Only continuity of translations and the Hausdorff
property are used, so the argument proves `not_compactSpace` for Hausdorff topologies with
separately continuous multiplication (`variants.hausdorff`); the main statement follows.
-/

namespace Funktor.ScottishBook96

open Equiv

/-- The transposition `(0 1)`. -/
abbrev τ : Perm ℕ := swap 0 1

lemma conj_swap_one_apply_zero {n : ℕ} (h0 : n ≠ 0) : (swap 1 n * τ * (swap 1 n)⁻¹) 0 = n := by
  rw [← swap_apply_apply, swap_apply_of_ne_of_ne (by norm_num) (Ne.symm h0), swap_apply_left,
    swap_apply_left]

/-- The permutations conjugating `τ` to `swap a b`. -/
def S (p : ℕ × ℕ) : Set (Perm ℕ) := {g | g * τ = swap p.1 p.2 * g}

lemma mem_S {g : Perm ℕ} {p : ℕ × ℕ} : g ∈ S p ↔ g * τ = swap p.1 p.2 * g := Iff.rfl

/-- No Hausdorff topology on `Perm ℕ` with separately continuous multiplication is compact. -/
theorem not_compactSpace [TopologicalSpace (Perm ℕ)] [T2Space (Perm ℕ)]
    [SeparatelyContinuousMul (Perm ℕ)] : ¬ CompactSpace (Perm ℕ) := by
  intro hcpt
  -- the sets `S p` are closed and cover the group
  have hclosed : ∀ p, IsClosed (S p) := fun p ↦
    isClosed_eq (continuous_mul_const τ) (continuous_const_mul (swap p.1 p.2))
  have hcover : ⋃ p, S p = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr ⟨(g 0, g 1), mul_swap_eq_swap_mul g 0 1⟩
  obtain ⟨p, u, hu⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  -- near `1`, every permutation commutes with `τ`
  have hcomm : ∀ y, u * y ∈ interior (S p) → y * τ = τ * y := by
    intro y hy
    have h1 := mem_S.mp (interior_subset hy)
    have h2 := mem_S.mp (interior_subset hu)
    apply mul_left_cancel (a := u)
    rw [← mul_assoc, h1, ← mul_assoc, ← h2, mul_assoc]
  -- the translates of that neighbourhood cover; finitely many suffice
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun g : Perm ℕ ↦ {x | u * (g⁻¹ * x) ∈ interior (S p)})
    (fun g ↦ isOpen_interior.preimage ((continuous_const_mul u).comp (continuous_const_mul g⁻¹)))
    (fun g _ ↦ Set.mem_iUnion.mpr ⟨g, show u * (g⁻¹ * g) ∈ _ by rwa [inv_mul_cancel, mul_one]⟩)
  have hconj : ∀ x : Perm ℕ, ∃ g ∈ T, x * τ * x⁻¹ = g * τ * g⁻¹ := by
    intro x
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    refine ⟨g, hg, ?_⟩
    have hc := hcomm _ hx
    calc x * τ * x⁻¹ = g * ((g⁻¹ * x) * τ) * x⁻¹ := by group
      _ = g * (τ * (g⁻¹ * x)) * x⁻¹ := by rw [hc]
      _ = g * τ * g⁻¹ := by group
  -- but `(1 n) τ (1 n)⁻¹` sends `0` to `n`, so infinitely many values occur
  obtain ⟨g, hg, hx⟩ := hconj (swap 1 ((T.sup fun g ↦ (g * τ * g⁻¹) 0) + 1))
  have hle := Finset.le_sup (f := fun g ↦ (g * τ * g⁻¹) 0) hg
  rw [← hx, conj_swap_one_apply_zero (by omega)] at hle
  omega

theorem scottish_book_96_variants_hausdorff :
    type_of% ScottishBook96.scottish_book_96.variants.hausdorff := by
  rintro ⟨t, _, _, hcpt⟩
  exact not_compactSpace hcpt

theorem scottish_book_96 : type_of% ScottishBook96.scottish_book_96 := by
  rintro ⟨t, _, _, hcpt⟩
  exact not_compactSpace hcpt

end Funktor.ScottishBook96
