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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Limit
public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Phase

/-!
# The sequence of phases and the limit homeomorphism

Starting from the identity charts at level `0`, phases with `ε = (1/2) ^ j` give a sequence of
states; cells are frozen across states, so the abstract limit (`Cells.homeo`) applies to
`A j = χ₁` and `B j = χ₂` of the `j`-th state. The limit maps the domain cell `χ₁ (box s)` onto the
target cell `χ₂ (box s)` for every word `s`.
-/

@[expose] public section

open MeasureTheory Measure Set Function

namespace OxtobyUlam

variable {n : ℕ} [NeZero n] {ρ₁ ρ₂ : Measure (Fin n → ℝ)}

/-- A state of the construction. -/
structure MState (ρ₁ ρ₂ : Measure (Fin n → ℝ)) where
  /-- the level -/
  K : ℕ
  /-- the cuts -/
  cut : List Bool → ℝ
  /-- the domain chart -/
  χ₁ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)
  /-- the target chart -/
  χ₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)
  inv : Inv ρ₁ ρ₂ cut χ₁ χ₂ K

/-- `M'` follows `M` by a phase with smallness `(1/2) ^ j`. -/
def MState.Next (M M' : MState ρ₁ ρ₂) (j : ℕ) : Prop :=
  M.K + 1 ≤ M'.K ∧ (∀ s : List Bool, s.length < M.K → M'.cut s = M.cut s) ∧
    (∀ s : List Bool, s.length ≤ M.K →
      M'.χ₁ '' (box M'.cut s).set = M.χ₁ '' (box M.cut s).set ∧
        M'.χ₂ '' (box M'.cut s).set = M.χ₂ '' (box M.cut s).set) ∧
    ∀ s : List Bool, s.length = M'.K →
      (∀ x ∈ M'.χ₁ '' (box M'.cut s).set, ∀ y ∈ M'.χ₁ '' (box M'.cut s).set,
        dist x y < (1 / 2 : ℝ) ^ j) ∧
      (∀ x ∈ M'.χ₂ '' (box M'.cut s).set, ∀ y ∈ M'.χ₂ '' (box M'.cut s).set,
        dist x y < (1 / 2 : ℝ) ^ j)

section Seq

variable [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₁] [NullSingletonClass ρ₂]
  (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂)

include hp₁ hp₂ in
theorem MState.exists_next (M : MState ρ₁ ρ₂) (j : ℕ) : ∃ M' : MState ρ₁ ρ₂, M.Next M' j := by
  obtain ⟨K', hK', cut', χ₁', χ₂', hag, hI, hfr, hsm⟩ :=
    M.inv.phase hp₁ hp₂ (ε := (1 / 2 : ℝ) ^ j) (by positivity)
  exact ⟨⟨K', cut', χ₁', χ₂', hI⟩, hK', hag, hfr, hsm⟩

/-- The sequence of states. -/
noncomputable def mseq (M₀ : MState ρ₁ ρ₂) : ℕ → MState ρ₁ ρ₂
  | 0 => M₀
  | j + 1 => Classical.choose (MState.exists_next hp₁ hp₂ (mseq M₀ j) j)

variable (M₀ : MState ρ₁ ρ₂)

theorem mseq_next (j : ℕ) : (mseq hp₁ hp₂ M₀ j).Next (mseq hp₁ hp₂ M₀ (j + 1)) j :=
  Classical.choose_spec (MState.exists_next hp₁ hp₂ (mseq hp₁ hp₂ M₀ j) j)

theorem le_mseq_K : ∀ j, j ≤ (mseq hp₁ hp₂ M₀ j).K
  | 0 => Nat.zero_le _
  | j + 1 => by have := (mseq_next hp₁ hp₂ M₀ j).1; have := le_mseq_K j; omega

theorem mseq_K_mono {j j' : ℕ} (h : j ≤ j') : (mseq hp₁ hp₂ M₀ j).K ≤ (mseq hp₁ hp₂ M₀ j').K := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((mseq_next hp₁ hp₂ M₀ _).1.trans' (Nat.le_succ _))

/-- Cuts and cells of a state persist in all later states. -/
theorem mseq_frozen {j j' : ℕ} (h : j ≤ j') :
    (∀ s : List Bool, s.length < (mseq hp₁ hp₂ M₀ j).K →
      (mseq hp₁ hp₂ M₀ j').cut s = (mseq hp₁ hp₂ M₀ j).cut s) ∧
    ∀ s : List Bool, s.length ≤ (mseq hp₁ hp₂ M₀ j).K →
      (mseq hp₁ hp₂ M₀ j').χ₁ '' (box (mseq hp₁ hp₂ M₀ j').cut s).set =
          (mseq hp₁ hp₂ M₀ j).χ₁ '' (box (mseq hp₁ hp₂ M₀ j).cut s).set ∧
        (mseq hp₁ hp₂ M₀ j').χ₂ '' (box (mseq hp₁ hp₂ M₀ j').cut s).set =
          (mseq hp₁ hp₂ M₀ j).χ₂ '' (box (mseq hp₁ hp₂ M₀ j).cut s).set := by
  induction h with
  | refl => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | @step j'' hle ih =>
    obtain ⟨-, hag, hfr, -⟩ := mseq_next hp₁ hp₂ M₀ j''
    have hK := mseq_K_mono hp₁ hp₂ M₀ hle
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
    · rw [hag s (by omega), ih.1 s hs]
    · rw [(hfr s (by omega)).1, (ih.2 s hs).1]
    · rw [(hfr s (by omega)).2, (ih.2 s hs).2]

/-- The box of a word does not change from the state where it is first defined. -/
theorem mseq_box {j j' : ℕ} (h : j ≤ j') {s : List Bool} (hs : s.length ≤ (mseq hp₁ hp₂ M₀ j).K) :
    box (n := n) (mseq hp₁ hp₂ M₀ j').cut s = box (mseq hp₁ hp₂ M₀ j).cut s :=
  box_congr (mseq_frozen hp₁ hp₂ M₀ h).1 s hs

/-- Every word gives a frozen set. -/
theorem mseq_frozen_word (j : ℕ) {s : List Bool} (hs : s.length ≤ (mseq hp₁ hp₂ M₀ (j + 1)).K) :
    Frozen (fun i ↦ (mseq hp₁ hp₂ M₀ i).χ₁) (fun i ↦ (mseq hp₁ hp₂ M₀ i).χ₂) j
      (box (mseq hp₁ hp₂ M₀ (j + 1)).cut s).set := by
  refine ⟨BoxC.isClosed_set _, fun j' hj' ↦ ?_⟩
  have := (mseq_frozen hp₁ hp₂ M₀ hj').2 s hs
  rw [mseq_box hp₁ hp₂ M₀ hj' hs] at this
  exact this

/-- The hypotheses of the abstract limit. -/
theorem mseq_cells :
    Cells cubeIoo (fun i ↦ (mseq hp₁ hp₂ M₀ i).χ₁) (fun i ↦ (mseq hp₁ hp₂ M₀ i).χ₂) := by
  have hcover : ∀ j (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)), (∀ x, x ∉ cubeIoo → χ x = x) →
      ∀ x ∈ cubeIoo, ∃ s : List Bool, s.length = (mseq hp₁ hp₂ M₀ (j + 1)).K ∧
        x ∈ χ '' (box (mseq hp₁ hp₂ M₀ (j + 1)).cut s).set := by
    intro j χ hfix x hx
    have hy : χ.symm x ∈ cubeIoo := by
      have hfix' : ∀ x, x ∉ cubeIoo → χ.symm x = x := fun x hx ↦ symm_eq_self_of_fix (hfix x hx)
      exact mapsTo_cubeIoo hfix' hx
    have hyQ : χ.symm x ∈ Icc (0 : Fin n → ℝ) 1 :=
      ⟨fun i ↦ (hy i (mem_univ i)).1.le, fun i ↦ (hy i (mem_univ i)).2.le⟩
    obtain ⟨s, hs, hys⟩ := exists_mem_box (mseq hp₁ hp₂ M₀ (j + 1)).inv.valid hyQ _ le_rfl
    exact ⟨s, hs, χ.symm x, hys, by simp⟩
  refine ⟨fun j ↦ (mseq hp₁ hp₂ M₀ j).inv.fix₁, fun j ↦ (mseq hp₁ hp₂ M₀ j).inv.fix₂,
    fun j x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := hcover j _ (mseq hp₁ hp₂ M₀ (j + 1)).inv.fix₁ x hx
    exact ⟨_, ⟨mseq_frozen_word hp₁ hp₂ M₀ j hs.le, ((mseq_next hp₁ hp₂ M₀ j).2.2.2 s hs).1,
      ((mseq_next hp₁ hp₂ M₀ j).2.2.2 s hs).2⟩, hxs⟩
  · obtain ⟨s, hs, hxs⟩ := hcover j _ (mseq hp₁ hp₂ M₀ (j + 1)).inv.fix₂ x hx
    exact ⟨_, ⟨mseq_frozen_word hp₁ hp₂ M₀ j hs.le, ((mseq_next hp₁ hp₂ M₀ j).2.2.2 s hs).1,
      ((mseq_next hp₁ hp₂ M₀ j).2.2.2 s hs).2⟩, hxs⟩

end Seq

end OxtobyUlam
