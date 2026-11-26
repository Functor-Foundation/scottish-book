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
import FormalConjectures.ScottishBook.«49»
import FormalConjecturesForMathlib.Analysis.Normed.Module.SzlenkLp

/-!
# Scottish Book entry 49 (i): no universal space for separable reflexive spaces

Proof of `ScottishBook49.scottish_book_49.parts.i` (type identical with the statement): there is
no separable reflexive Banach space into which every separable reflexive Banach space embeds
isomorphically (Szlenk 1968; Mauldin 2015, Diestel's commentary, pp. 126–127). The proof is the
Szlenk index argument of `Funktor/ScottishBook49iii.lean`; Szlenk's paper was not consulted and
the test spaces are our own choice:

* a separable reflexive `U` has a separable dual
  (`NormedSpace.IsReflexive.separableSpace_strongDual`),
  so the Szlenk iterates of its dual balls vanish below a countable ordinal `β`;
* for every countable `β` there is a separable reflexive space `X_β` with a nonempty `β`-th
  iterate (`exists_reflexive_iterate`, by induction on `β`): `X_0 = ℝ`, and for `β > 0`,
  `X_β = (ℓ²-sum of X_{δ k}) ⊕₁ ℝ` with `δ k < β` nondecreasing and eventually above every
  ordinal below `β`;
* an isomorphic embedding `X_β → U` would make that iterate empty
  (`WeakDual.Szlenk.iterate_closedBall_eq_empty_of_embedding`).
-/

open Filter Topology

namespace Funktor.ScottishBook49i

open WeakDual WeakDual.Szlenk NormedSpace Set Metric Ordinal Cardinal

/-- For every countable ordinal `β` there is a separable reflexive Banach space whose dual ball
has a functional of norm at least `1 / 2` in its `β`-th Szlenk iterate (`ε = 1 / 4`). -/
theorem exists_reflexive_iterate (β : Ordinal.{0}) (hβ : β < ω₁) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      TopologicalSpace.SeparableSpace X ∧ IsReflexive ℝ X ∧
      ∃ y ∈ iterate (1 / 4) (dualBall X) β, 1 / 2 ≤ ‖toStrongDual y‖ := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
  rcases eq_or_ne β 0 with rfl | hβ0
  · refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
      isReflexive_of_finiteDimensional, StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ), ?_, ?_⟩
    · simp
    · norm_num
  have hcount : (Iio β).Countable := by
    rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, lift_le_aleph0]
    have h := hβ
    rw [← ord_aleph, lt_ord] at h
    rwa [← succ_aleph0, Order.lt_succ_iff] at h
  obtain ⟨f, hf⟩ := hcount.exists_eq_range ⟨0, pos_iff_ne_zero.2 hβ0⟩
  have hfβ : ∀ j, f j < β := fun j => by
    have : f j ∈ Iio β := hf ▸ mem_range_self j
    exact this
  set δ : ℕ → Ordinal.{0} := fun k => (Finset.range (k + 1)).sup f
  have hδβ : ∀ k, δ k < β := fun k =>
    (Finset.sup_lt_iff (pos_iff_ne_zero.2 hβ0)).2 fun j _ => hfβ j
  have hδf : ∀ j k, j ≤ k → f j ≤ δ k := fun j k hjk =>
    Finset.le_sup (f := f) (Finset.mem_range.2 (by omega))
  have hex := fun k => ih (δ k) (hδβ k) ((hδβ k).trans hβ)
  choose X i1 i2 i3 hsep hrefl y hy hy' using hex
  let _ : ∀ k, NormedAddCommGroup (X k) := i1
  let _ : ∀ k, NormedSpace ℝ (X k) := i2
  let _ : ∀ k, CompleteSpace (X k) := i3
  let _ : ∀ k, TopologicalSpace.SeparableSpace (X k) := hsep
  have h0 : (0 : WeakDual ℝ (lp X 2)) ∈ iterate (1 / 4) (dualBall (lp X 2)) β :=
    zero_mem_iterate_lp (by norm_num) δ y hy hy' β fun δ' hδ' m => by
      have : δ' ∈ range f := hf ▸ hδ'
      obtain ⟨j, rfl⟩ := this
      exact ⟨max m j, le_max_left _ _, hδf j _ (le_max_right _ _)⟩
  obtain ⟨z, hz, hz'⟩ := exists_mem_iterate_l1 h0
  have hS : TopologicalSpace.SeparableSpace (lp X 2) := lp.separableSpace_of_ne_top (by norm_num)
  refine ⟨WithLp 1 (lp X 2 × ℝ), inferInstance, inferInstance, inferInstance, ?_, ?_, z, hz, hz'⟩
  · rw [← TopologicalSpace.isSeparable_univ_iff]
    have e := (WithLp.prodContinuousLinearEquiv 1 ℝ (lp X 2) ℝ).symm
    have := TopologicalSpace.isSeparable_range e.continuous
    rwa [e.surjective.range_eq] at this
  · exact IsReflexive.of_equiv (WithLp.prodContinuousLinearEquiv 1 ℝ (lp X 2) ℝ).symm
      ((isReflexive_lp hrefl).prod isReflexive_of_finiteDimensional)

/-- Scottish Book 49 (i): no separable reflexive Banach space is isomorphically universal for
separable reflexive Banach spaces. -/
theorem scottish_book_49.parts.i :
    ¬ ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U),
      TopologicalSpace.SeparableSpace U ∧ ScottishBook49.IsReflexive U ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        TopologicalSpace.SeparableSpace E → ScottishBook49.IsReflexive E →
          ScottishBook49.EmbedsIsomorphically E U := by
  rintro ⟨U, _, _, _, hUsep, hUrefl, huniv⟩
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ U) :=
    IsReflexive.separableSpace_strongDual (E := U) hUrefl
  have hβ : ∀ n : ℕ, ∃ β < ω₁, iterate (1 / ((n : ℝ) + 1))
      (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) ((n : ℝ) + 1)) β = ∅ := fun n =>
    exists_lt_omega_one_iterate_eq_empty (by positivity) (WeakDual.isCompact_closedBall 0 _)
  choose β hβlt hβ using hβ
  obtain ⟨E, _, _, _, hEsep, hErefl, y, hy, -⟩ :=
    exists_reflexive_iterate (⨆ m, β m) (Ordinal.iSup_lt_omega_one hβlt)
  obtain ⟨T, c, hc, hT⟩ := huniv E hEsep hErefl
  set M : ℝ := ‖T‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max (8 * M) (1 / c))
  have hn1 : 8 * M ≤ (n : ℝ) + 1 := by linarith [le_max_left (8 * M) (1 / c)]
  have hn2 : 1 / c ≤ (n : ℝ) + 1 := by linarith [le_max_right (8 * M) (1 / c)]
  have hempty : iterate (1 / 4 / (2 * M))
      (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) (1 / c)) (⨆ m, β m) = ∅ := by
    refine Set.eq_empty_of_subset_empty ?_
    calc _ ⊆ iterate (1 / ((n : ℝ) + 1))
          (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) ((n : ℝ) + 1)) (⨆ m, β m) :=
          iterate_anti (by
              rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
              linarith)
            (Set.preimage_mono (closedBall_subset_closedBall hn2)) _
      _ ⊆ iterate (1 / ((n : ℝ) + 1))
          (toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ U) ((n : ℝ) + 1)) (β n) :=
          iterate_antitone _ _ (Ordinal.le_iSup β n)
      _ = ∅ := hβ n
  have h0 := iterate_closedBall_eq_empty_of_embedding T hc hT hM (by simp [M]) zero_le_one
    (ε := 1 / 4) hempty
  have : y ∈ (∅ : Set (WeakDual ℝ E)) := h0 ▸ hy
  exact this

example : type_of% scottish_book_49.parts.i =
    type_of% ScottishBook49.scottish_book_49.parts.i := rfl

end Funktor.ScottishBook49i
