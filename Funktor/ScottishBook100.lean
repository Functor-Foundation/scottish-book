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
import FormalConjectures.ScottishBook.«100»
import FormalConjecturesForMathlib.Analysis.Normed.Module.RadialContraction
import FormalConjecturesForMathlib.Analysis.InnerProductSpace.SphereHomogeneous

/-!
# Scottish Book Problem 100: homeomorphisms of the sphere converging onto a closed set

Proof of `ScottishBook100.scottish_book_100`. We follow Mycielski's idea (2015 edition, pp. 185–186:
move points along meridians toward a pole by half their distance to `Z`) in a flat chart: in
`OnePoint ℝⁿ ≃ₜ Sⁿ` (Mathlib's `onePointEquivSphereOfFinrankEq`) the meridians from the north pole
are the rays from `0`, and points move toward `0` by half their Euclidean distance to `Z`. The
case of a single point uses translations instead of Mycielski's rotation argument.

* `radialContraction` (library, `Analysis/Normed/Module/RadialContraction`):
  `x ↦ (1 - d(x, Zf)/(2‖x‖)) x` for a closed `Zf ∋ 0`; on each ray it is `t ↦ t - d(tu, Zf)/2`,
  strictly increasing and at least `t/2`, so it is a bijection extending to a homeomorphism of
  `OnePoint ℝⁿ` fixing `∞` (`radialContractionOnePoint`). Its iterates converge to a point of `Zf`
  (`exists_tendsto_iterate_radialContraction`).
* `good_radial`: if `∞, 0 ∈ Z`, the iterates converge pointwise to a map onto `Z`.
* `good_infty`: if `Z = {∞}`, translations by `k v` converge pointwise to `∞`.
* `scottish_book_100`: a reflection of the sphere (library, `exists_homeomorph_sphere_apply_eq`)
  moves a point of `Z` to `∞`, a translation moves a finite point of `Z` (if any) to `0`;
  conjugation keeps pointwise convergence and the image of the limit.
-/

open Set Metric Filter Topology OnePoint

namespace Funktor.ScottishBook100

/-- `Good Z`: some homeomorphisms converge pointwise to a map onto `Z`. -/
def Good {X : Type*} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∃ (h : ℕ → X ≃ₜ X) (f : X → X), range f = Z ∧ ∀ x, Tendsto (fun k ↦ h k x) atTop (𝓝 (f x))

lemma Good.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {Z : Set Y} (h : Good (e.symm '' Z)) : Good Z := by
  obtain ⟨hs, f, hf, hconv⟩ := h
  refine ⟨fun k ↦ e.symm.trans ((hs k).trans e), e ∘ f ∘ e.symm, ?_, fun y ↦ ?_⟩
  · rw [range_comp, range_comp, e.symm.surjective.range_eq, image_univ, hf, ← image_comp,
      e.self_comp_symm, image_id]
  · exact (e.continuous.tendsto _).comp (hconv (e.symm y))

section OnePointPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The radial case**: `Z` contains `∞` and `0`. -/
lemma good_radial {Z : Set (OnePoint E)} (hZ : IsClosed Z) (hinf : ∞ ∈ Z)
    (h0 : ((0 : E) : OnePoint E) ∈ Z) : Good Z := by
  set Zf : Set E := (↑) ⁻¹' Z
  have hZf : IsClosed Zf := hZ.preimage OnePoint.continuous_coe
  have h0' : (0 : E) ∈ Zf := h0
  set H := radialContractionOnePoint h0'
  set hs : ℕ → OnePoint E ≃ₜ OnePoint E :=
    fun k ↦ Nat.rec (Homeomorph.refl _) (fun _ g ↦ g.trans H) k
  have hsk : ∀ k p, hs k p = (OnePoint.map (radialContraction Zf))^[k] p := by
    intro k p
    induction k with
    | zero => rfl
    | succ k ih =>
      show H (hs k p) = _
      rw [coe_radialContractionOnePoint, ih, Function.iterate_succ_apply']
  choose L hLZ hL using fun x ↦ exists_tendsto_iterate_radialContraction h0' hZf x
  set f : OnePoint E → OnePoint E := fun p ↦ OnePoint.elim p ∞ fun x ↦ (L x : OnePoint E)
  refine ⟨hs, f, ?_, fun p ↦ ?_⟩
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      induction p using OnePoint.rec
      · exact hinf
      · exact hLZ _
    · intro hq
      induction q using OnePoint.rec
      · exact ⟨∞, rfl⟩
      · rename_i x
        refine ⟨x, ?_⟩
        show ((L x : E) : OnePoint E) = x
        have hconst : Tendsto (fun m ↦ (radialContraction Zf)^[m] x) atTop (𝓝 x) := by
          refine tendsto_const_nhds.congr fun m ↦ ?_
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', ← ih,
              radialContraction_of_mem (s := Zf) (show x ∈ Zf from hq)]
        rw [tendsto_nhds_unique (hL x) hconst]
  · induction p using OnePoint.rec
    · simp only [hsk, OnePoint.map_iterate_infty]
      exact tendsto_const_nhds
    · rename_i x
      simp only [hsk, OnePoint.map_iterate_coe]
      exact (OnePoint.continuous_coe.tendsto _).comp (hL x)

/-- **Only `∞`**: translations run away to `∞`. -/
lemma good_infty {v : E} (hv : v ≠ 0) : Good ({∞} : Set (OnePoint E)) := by
  refine ⟨fun k ↦ (Homeomorph.addRight ((k : ℝ) • v)).onePointCongr, fun _ ↦ ∞, ?_, fun p ↦ ?_⟩
  · ext q; simp
  · induction p using OnePoint.rec
    · exact tendsto_const_nhds
    · rename_i x
      show Tendsto (fun k : ℕ ↦ ((x + (k : ℝ) • v : E) : OnePoint E)) atTop (𝓝 ∞)
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
        tendsto_comap_iff]
      have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖v‖ - ‖x‖) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hvpos)
      refine tendsto_atTop_mono (fun k ↦ ?_) h1
      show (k : ℝ) * ‖v‖ - ‖x‖ ≤ ‖x + (k : ℝ) • v‖
      have := norm_sub_norm_le ((k : ℝ) • v) (-x)
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), norm_neg, sub_neg_eq_add,
        add_comm] at this
      linarith

/-- **`∞ ∈ Z`**: translate a finite point of `Z` to `0`, or use translations if there is none. -/
lemma good_of_infty_mem {Z : Set (OnePoint E)} (hZ : IsClosed Z) (hinf : ∞ ∈ Z) {v : E}
    (hv : v ≠ 0) : Good Z := by
  by_cases hfin : ∃ z : E, (z : OnePoint E) ∈ Z
  · obtain ⟨z, hz⟩ := hfin
    set e : OnePoint E ≃ₜ OnePoint E := (Homeomorph.addRight z).onePointCongr
    refine Good.of_homeomorph e (good_radial ?_ ?_ ?_)
    · exact (e.symm.isClosedMap _ hZ)
    · exact ⟨∞, hinf, rfl⟩
    · refine ⟨z, hz, ?_⟩
      show ((z + -z : E) : OnePoint E) = ((0 : E) : OnePoint E)
      rw [add_neg_cancel]
  · push Not at hfin
    have : Z = {∞} := by
      ext q
      induction q using OnePoint.rec
      · simp [hinf]
      · rename_i x; simp [hfin x, OnePoint.coe_ne_infty]
    rw [this]
    exact good_infty hv

end OnePointPart

open _root_.ScottishBook100 in
theorem scottish_book_100 : type_of% ScottishBook100.scottish_book_100 := by
  intro n hn Z hZ hne
  set E := EuclideanSpace ℝ (Fin n)
  have hfr : Module.finrank ℝ E + 1 = Fintype.card (Fin (n + 1)) := by simp [E]
  set e : OnePoint E ≃ₜ Sph n := onePointEquivSphereOfFinrankEq hfr
  have hv : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : E) ≠ 0 := by
    intro h
    have := congrArg (fun w : E ↦ w ⟨0, hn⟩) h
    simp at this
  suffices Good Z by exact this
  refine Good.of_homeomorph e ?_
  set W := e.symm '' Z
  have hW : IsClosed W := e.symm.isClosedMap _ hZ
  obtain ⟨p, hp⟩ : W.Nonempty := hne.image _
  obtain ⟨φ, hφ⟩ := exists_homeomorph_sphere_apply_eq (e p) (e ∞)
  set Φ : OnePoint E ≃ₜ OnePoint E := e.trans (φ.trans e.symm)
  have hΦ : Φ p = ∞ := by show e.symm (φ (e p)) = ∞; rw [hφ, e.symm_apply_apply]
  refine Good.of_homeomorph Φ.symm ?_
  rw [Homeomorph.symm_symm]
  exact good_of_infty_mem (Φ.isClosedMap _ hW) ⟨p, hp, hΦ⟩ hv

end Funktor.ScottishBook100
