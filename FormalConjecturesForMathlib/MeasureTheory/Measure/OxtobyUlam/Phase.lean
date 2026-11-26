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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Step

/-!
# Phases

Iterating `Inv.step` with one side moving keeps the other chart fixed, so the cells on the fixed
side become small once the boxes are small (uniform continuity on the cube). A phase first moves
side 1 until the cells of side 2 are `ε`-small, then moves side 2 until the cells of side 1 are
`ε`-small; nesting keeps the side-2 cells small. Cells of the starting level do not change.

## Main statements

* `OxtobyUlam.box_set_subset_drop`: a box lies in the box of each of its ancestors.
* `OxtobyUlam.image_box_small_of_frozen`: smallness of the image cells of one level passes to all
  deeper levels of a state whose image cells of that level are frozen.
* `OxtobyUlam.Inv.iterate_symm`: `Inv.iterate` with side 2 moving.
* `OxtobyUlam.Inv.phase`: a phase.
-/

@[expose] public section

open MeasureTheory Measure Set Function

namespace OxtobyUlam

variable {n : ℕ} [NeZero n]

/-- Boxes of a deep enough level are `δ`-small, uniformly in the cuts. -/
theorem exists_level_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ (cut : List Bool → ℝ) (K : ℕ), Valid (n := n) cut K → ∀ s : List Bool,
      k₀ ≤ s.length → s.length ≤ K →
      ∀ x ∈ (box (n := n) cut s).set, ∀ y ∈ (box (n := n) cut s).set, dist x y < δ := by
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨q * n, fun cut K h s hk hs x hx y hy ↦ ?_⟩
  have hside : ∀ j, (box (n := n) cut s).2 j - (box cut s).1 j ≤ (2 / 3 : ℝ) ^ q := by
    intro j
    refine (side_le h s hs j).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
    calc q = q * n / n := by rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne n))]
      _ ≤ s.length / n := Nat.div_le_div_right hk
      _ ≤ cnt j s.length := div_le_cnt j _
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun j ↦ ?_) hq
  rw [Real.dist_eq, abs_le]
  have := hside j
  constructor <;> linarith [hx.1 j, hx.2 j, hy.1 j, hy.2 j]

/-- A box lies in the box of each of its ancestors: dropping the `m` finest letters of the word
enlarges the box. -/
theorem box_set_subset_drop {cut : List Bool → ℝ} {K : ℕ} (h : Valid (n := n) cut K)
    {s : List Bool} (hs : s.length ≤ K) (m : ℕ) :
    (box (n := n) cut s).set ⊆ (box (n := n) cut (s.drop m)).set := by
  conv_lhs => rw [← List.take_append_drop m s]
  exact box_set_subset_of_suffix h (s.take m) (by rwa [List.take_append_drop])

/-- Images of small boxes under a fixed homeomorphism are small. -/
theorem exists_level_image_small (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ (cut : List Bool → ℝ) (K : ℕ), Valid (n := n) cut K → ∀ s : List Bool,
      k₀ ≤ s.length → s.length ≤ K →
      ∀ x ∈ χ '' (box (n := n) cut s).set, ∀ y ∈ χ '' (box (n := n) cut s).set, dist x y < ε := by
  have huc := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    χ.continuous.continuousOn
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨k₀, hk₀⟩ := exists_level_small (n := n) hδ
  refine ⟨k₀, fun cut K h s hk hs x hx y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact hδε x (box_set_subset_cube h hs hx) y (box_set_subset_cube h hs hy)
    (hk₀ cut K h s hk hs x hx y hy)

/-- If the images under `χ` of the boxes of level `L` are `ε`-small, and a valid state
`(cut', χ')` of level `K'` has the same image cells as `(cut, χ)` up to level `L`, then the
images under `χ'` of all its boxes of level between `L` and `K'` are `ε`-small. -/
theorem image_box_small_of_frozen {cut cut' : List Bool → ℝ} {χ χ' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    {L K' : ℕ} (hv : Valid (n := n) cut' K')
    (hfr : ∀ s : List Bool, s.length ≤ L → χ' '' (box cut' s).set = χ '' (box cut s).set)
    {ε : ℝ} (hsmall : ∀ u : List Bool, u.length = L →
      ∀ x ∈ χ '' (box (n := n) cut u).set, ∀ y ∈ χ '' (box (n := n) cut u).set, dist x y < ε) :
    ∀ s : List Bool, L ≤ s.length → s.length ≤ K' →
      ∀ x ∈ χ' '' (box (n := n) cut' s).set, ∀ y ∈ χ' '' (box (n := n) cut' s).set,
        dist x y < ε := by
  intro s hL hs x hx y hy
  have hul : (s.drop (s.length - L)).length = L := by simp; omega
  have himg : χ' '' (box (n := n) cut' s).set ⊆ χ '' (box cut (s.drop (s.length - L))).set := by
    rw [← hfr _ hul.le]; exact image_mono (box_set_subset_drop hv hs _)
  exact hsmall _ hul x (himg hx) y (himg hy)

variable {ρ₁ ρ₂ : Measure (Fin n → ℝ)} {χ₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} {K : ℕ}

/-- Iterating steps with side 1 moving. -/
theorem Inv.iterate [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₁]
    (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂) :
    ∀ (N : ℕ) (cut : List Bool → ℝ) (χ₁ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)),
      Inv ρ₁ ρ₂ cut χ₁ χ₂ K →
      ∃ cut' : List Bool → ℝ, ∃ χ₁' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
        (∀ s : List Bool, s.length < K → cut' s = cut s) ∧ Inv ρ₁ ρ₂ cut' χ₁' χ₂ (K + N) ∧
        ∀ s : List Bool, s.length ≤ K → χ₁' '' (box cut' s).set = χ₁ '' (box cut s).set
  | 0, cut, χ₁, hI => ⟨cut, χ₁, fun _ _ ↦ rfl, hI, fun _ _ ↦ rfl⟩
  | N + 1, cut, χ₁, hI => by
    obtain ⟨cut', χ₁', hag, hI', hfr⟩ := Inv.iterate hp₁ hp₂ N cut χ₁ hI
    obtain ⟨cut'', χ₁'', hag', hI'', hfr'⟩ := hI'.step hp₁ hp₂
    refine ⟨cut'', χ₁'', fun s hs ↦ ?_, hI'', fun s hs ↦ ?_⟩
    · rw [hag' s (by omega), hag s hs]
    · rw [hfr' s (by omega), hfr s hs]

/-- Iterating steps with side 2 moving: `Inv.iterate` applied to the swapped state. -/
theorem Inv.iterate_symm [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₂]
    (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂) {cut : List Bool → ℝ}
    {χ₁ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (hI : Inv ρ₁ ρ₂ cut χ₁ χ₂ K) (N : ℕ) :
    ∃ cut' : List Bool → ℝ, ∃ χ₂' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      (∀ s : List Bool, s.length < K → cut' s = cut s) ∧ Inv ρ₁ ρ₂ cut' χ₁ χ₂' (K + N) ∧
        ∀ s : List Bool, s.length ≤ K → χ₂' '' (box cut' s).set = χ₂ '' (box cut s).set := by
  obtain ⟨cut', χ₂', hag, hI', hfr⟩ :=
    Inv.iterate (ρ₁ := ρ₂) (ρ₂ := ρ₁) (χ₂ := χ₁) hp₂ hp₁ N cut χ₂ hI.symm
  exact ⟨cut', χ₂', hag, hI'.symm, hfr⟩

/-- **A phase.** From a state of level `K`, reach a deeper level where the cells on both sides are
`ε`-small, keeping the cells of level at most `K`. -/
theorem Inv.phase [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₁]
    [NullSingletonClass ρ₂] (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂) {cut : List Bool → ℝ}
    {χ₁ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (hI : Inv ρ₁ ρ₂ cut χ₁ χ₂ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : ℕ, K + 1 ≤ K' ∧ ∃ cut' : List Bool → ℝ, ∃ χ₁' χ₂' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      (∀ s : List Bool, s.length < K → cut' s = cut s) ∧ Inv ρ₁ ρ₂ cut' χ₁' χ₂' K' ∧
      (∀ s : List Bool, s.length ≤ K → χ₁' '' (box cut' s).set = χ₁ '' (box cut s).set ∧
        χ₂' '' (box cut' s).set = χ₂ '' (box cut s).set) ∧
      ∀ s : List Bool, s.length = K' →
        (∀ x ∈ χ₁' '' (box (n := n) cut' s).set, ∀ y ∈ χ₁' '' (box (n := n) cut' s).set,
          dist x y < ε) ∧
        (∀ x ∈ χ₂' '' (box (n := n) cut' s).set, ∀ y ∈ χ₂' '' (box (n := n) cut' s).set,
          dist x y < ε) := by
  obtain ⟨k₂, hk₂⟩ := exists_level_image_small χ₂ hε
  obtain ⟨cut₁, χ₁a, hag₁, hI₁, hfr₁⟩ := Inv.iterate (χ₂ := χ₂) hp₁ hp₂ (k₂ + 1) cut χ₁ hI
  obtain ⟨k₁, hk₁⟩ := exists_level_image_small χ₁a hε
  obtain ⟨cut₂, χ₂b, hag₂, hI₂, hfr₂⟩ := hI₁.iterate_symm hp₁ hp₂ k₁
  refine ⟨K + (k₂ + 1) + k₁, by omega, cut₂, χ₁a, χ₂b, fun s hs ↦ ?_, hI₂, fun s hs ↦ ⟨?_, ?_⟩,
    fun s hs ↦ ⟨hk₁ cut₂ _ hI₂.valid s (by omega) hs.le, ?_⟩⟩
  · rw [hag₂ s (by omega), hag₁ s hs]
  · rw [box_congr hag₂ s (by omega), hfr₁ s hs]
  · rw [hfr₂ s (by omega), box_congr hag₁ s hs]
  · exact image_box_small_of_frozen hI₂.valid hfr₂
      (fun u hu ↦ hk₂ cut₁ _ hI₁.valid u (by omega) hu.le) s (by omega) hs.le

end OxtobyUlam
