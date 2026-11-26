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
import FormalConjectures.ScottishBook.«35»

/-!
# Scottish Book Problem 35: the projective Hilbert space is not homeomorphic to `ℓ²`

Proof of `ScottishBook35.scottish_book_35` (the negative answer of Holsztyński's commentary,
Mauldin 2015, p. 103), details in our words. The map `p : S → ProjHilb`, `y ↦ {y, -y}`, from the
unit sphere of `ℓ²` satisfies `dist (p y) (p z) = min ‖y - z‖ ‖y + z‖` (Hausdorff distance of two
diameters). Hence `p` is an isometry on balls of radius `1/2` with open image, so a local
homeomorphism; it is a closed map (images of closed sets are images of closed symmetric sets, whose
complements are images of open sets), and its fibres have at most two points. By Mathlib's
criterion `p` is a covering map. The half great circle from `e₀` to `-e₀` projects to a loop; if
`ProjHilb` were homeomorphic to the contractible space `ℓ²`, the loop would be null-homotopic and
its lift would end at `e₀`, not at `-e₀`.
-/

open ScottishBook35

namespace Funktor.ScottishBook35

open Metric Set TopologicalSpace Topology

/-- The unit sphere of `ℓ²`. -/
abbrev S := Metric.sphere (0 : Hilb) 1

/-- The diameter `{y, -y}` as a nonempty compact set. -/
noncomputable def diam (y : Hilb) : NonemptyCompacts Hilb :=
  ⟨⟨{y, -y}, ((Set.finite_singleton _).insert y).isCompact⟩, insert_nonempty _ _⟩

lemma coe_diam (y : Hilb) : (diam y : Set Hilb) = {y, -y} := rfl

/-- The projection from the sphere to the projective Hilbert space. -/
noncomputable def p (y : S) : ProjHilb := ⟨diam y, y, by simp, rfl⟩

lemma near (y z : Hilb) : ∀ a ∈ ({y, -y} : Set Hilb), ∃ b ∈ ({z, -z} : Set Hilb),
    dist a b ≤ min ‖y - z‖ ‖y + z‖ := by
  have h1 : ‖-y - -z‖ = ‖y - z‖ := by rw [← norm_neg]; congr 1; abel
  have h2 : ‖-y - z‖ = ‖y + z‖ := by rw [← norm_neg]; congr 1; abel
  have h3 : ‖y - -z‖ = ‖y + z‖ := by rw [sub_neg_eq_add]
  rcases le_total ‖y - z‖ ‖y + z‖ with h | h <;> rintro a (rfl | rfl)
  · exact ⟨z, by simp, by rw [dist_eq_norm, min_eq_left h]⟩
  · exact ⟨-z, by simp, by rw [dist_eq_norm, h1, min_eq_left h]⟩
  · exact ⟨-z, by simp, by rw [dist_eq_norm, h3, min_eq_right h]⟩
  · exact ⟨z, by simp, by rw [dist_eq_norm, h2, min_eq_right h]⟩

/-- The Hausdorff distance of two diameters. -/
lemma hausdorffDist_pair (y z : Hilb) :
    hausdorffDist ({y, -y} : Set Hilb) {z, -z} = min ‖y - z‖ ‖y + z‖ := by
  refine le_antisymm (hausdorffDist_le_of_mem_dist (le_min (norm_nonneg _) (norm_nonneg _))
    (near y z) fun b hb ↦ ?_) ?_
  · obtain ⟨a, ha, hab⟩ := near z y b hb
    refine ⟨a, ha, hab.trans_eq ?_⟩
    rw [norm_sub_rev, add_comm]
  · have fin : hausdorffEDist ({y, -y} : Set Hilb) {z, -z} ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (insert_nonempty _ _) (insert_nonempty _ _)
        (Set.toFinite _).isBounded (Set.toFinite _).isBounded
    refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (mem_insert y _) fin)
    rw [le_infDist (insert_nonempty _ _)]
    rintro b (rfl | rfl)
    · rw [dist_eq_norm]
      exact min_le_left _ _
    · rw [dist_eq_norm, sub_neg_eq_add]
      exact min_le_right _ _

lemma dist_p (y z : S) : dist (p y) (p z) = min ‖(y : Hilb) - z‖ ‖(y : Hilb) + z‖ := by
  rw [Subtype.dist_eq, NonemptyCompacts.dist_eq]
  exact hausdorffDist_pair _ _

/-- The antipodal map of the sphere. -/
noncomputable def negS (y : S) : S := ⟨-y, by simp⟩

lemma continuous_negS : Continuous negS :=
  (continuous_subtype_val.neg).subtype_mk _

lemma negS_negS (y : S) : negS (negS y) = y := Subtype.ext (neg_neg _)

lemma p_negS (y : S) : p (negS y) = p y := by
  refine Subtype.ext (NonemptyCompacts.ext ?_)
  change ({-(y : Hilb), - -(y : Hilb)} : Set Hilb) = {(y : Hilb), -(y : Hilb)}
  rw [neg_neg, Set.pair_comm]

lemma p_eq_iff {y z : S} : p y = p z ↔ z = y ∨ z = negS y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : ({(y : Hilb), -(y : Hilb)} : Set Hilb) = {(z : Hilb), -(z : Hilb)} :=
      congrArg (fun L : ProjHilb ↦ ((L : NonemptyCompacts Hilb) : Set Hilb)) h
    have hz : (z : Hilb) ∈ ({(y : Hilb), -(y : Hilb)} : Set Hilb) := by
      rw [h']
      exact mem_insert _ _
    rcases hz with hz | hz
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr (Subtype.ext hz)
  · rintro (rfl | rfl)
    · rfl
    · exact (p_negS y).symm

lemma p_surjective : Function.Surjective p := by
  rintro ⟨L, x, hx, hL⟩
  exact ⟨⟨x, by simpa using hx⟩, Subtype.ext (NonemptyCompacts.ext hL.symm)⟩

lemma norm_add_ge {y z w : Hilb} (hy : ‖y‖ = 1) (hz : ‖z - y‖ < 1 / 2) (hw : ‖w - y‖ < 1 / 2) :
    ‖z - w‖ ≤ ‖z + w‖ := by
  have h1 : ‖z - w‖ ≤ ‖z - y‖ + ‖w - y‖ :=
    calc ‖z - w‖ = ‖(z - y) - (w - y)‖ := by congr 1; abel
      _ ≤ ‖z - y‖ + ‖w - y‖ := norm_sub_le _ _
  have h2 : 2 * ‖y‖ ≤ ‖z + w‖ + ‖z - y‖ + ‖w - y‖ := by
    have : (2 : ℝ) • y = (z + w) - (z - y) - (w - y) := by
      rw [two_smul]
      abel
    calc 2 * ‖y‖ = ‖(2 : ℝ) • y‖ := by rw [norm_smul, Real.norm_two]
      _ = ‖(z + w) - (z - y) - (w - y)‖ := by rw [this]
      _ ≤ ‖z + w‖ + ‖z - y‖ + ‖w - y‖ := norm_sub_le_of_le (norm_sub_le _ _) le_rfl
  linarith

lemma isLocalHomeomorph_p : IsLocalHomeomorph p := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro y
  refine ⟨ball y (1 / 2), ball_mem_nhds y (by norm_num), ?_⟩
  have hd : ∀ z : S, dist z y = ‖(z : Hilb) - y‖ := fun z ↦ by
    rw [Subtype.dist_eq, dist_eq_norm]
  have hy : ‖(y : Hilb)‖ = 1 := by simp
  have hiso : Isometry ((ball y (1 / 2)).domRestrict p) := by
    refine Isometry.of_dist_eq fun z w ↦ ?_
    have hz : ‖(z : Hilb) - y‖ < 1 / 2 := by
      have := z.2
      rwa [mem_ball, hd] at this
    have hw : ‖(w : Hilb) - y‖ < 1 / 2 := by
      have := w.2
      rwa [mem_ball, hd] at this
    change dist (p z) (p w) = dist z w
    rw [dist_p, min_eq_left (norm_add_ge hy hz hw), Subtype.dist_eq, Subtype.dist_eq,
      dist_eq_norm]
  refine ⟨hiso.isEmbedding, ?_⟩
  have hrange : range ((ball y (1 / 2)).domRestrict p) = ball (p y) (1 / 2) := by
    ext L
    constructor
    · rintro ⟨z, rfl⟩
      rw [mem_ball]
      change dist (p z) (p y) < 1 / 2
      rw [dist_p]
      have := z.2
      rw [mem_ball, hd] at this
      exact (min_le_left _ _).trans_lt this
    · intro hL
      obtain ⟨z, rfl⟩ := p_surjective L
      rw [mem_ball, dist_p] at hL
      rcases lt_or_ge ‖(z : Hilb) - y‖ (1 / 2) with h | h
      · exact ⟨⟨z, by rw [mem_ball, hd]; exact h⟩, rfl⟩
      · have h' : ‖(z : Hilb) + y‖ < 1 / 2 := by
          by_contra h''
          exact absurd hL (not_lt.2 (le_min h (not_lt.1 h'')))
        refine ⟨⟨negS z, ?_⟩, p_negS z⟩
        rw [mem_ball, hd]
        change ‖-(z : Hilb) - y‖ < 1 / 2
        have hneg : -(z : Hilb) - y = -((z : Hilb) + y) := by abel
        rw [hneg, norm_neg]
        exact h'
  rw [hrange]
  exact isOpen_ball

lemma isClosedMap_p : IsClosedMap p := by
  intro C hC
  have hD : IsClosed (C ∪ negS ⁻¹' C) := hC.union (hC.preimage continuous_negS)
  have hpD : p '' C = p '' (C ∪ negS ⁻¹' C) := by
    refine Subset.antisymm (image_mono subset_union_left) ?_
    rintro _ ⟨z, hz | hz, rfl⟩
    · exact ⟨z, hz, rfl⟩
    · exact ⟨negS z, hz, p_negS z⟩
  rw [hpD, ← isOpen_compl_iff]
  have hcompl : (p '' (C ∪ negS ⁻¹' C))ᶜ = p '' (C ∪ negS ⁻¹' C)ᶜ := by
    ext L
    obtain ⟨y, rfl⟩ := p_surjective L
    constructor
    · intro h
      exact ⟨y, fun hy ↦ h ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨z, hz, hzy⟩ ⟨w, hw, hwy⟩
      rcases p_eq_iff.1 (hwy.trans hzy.symm) with rfl | rfl
      · exact hz hw
      · apply hz
        rcases hw with hw | hw
        · right
          change negS (negS w) ∈ C
          rwa [negS_negS]
        · exact Or.inl hw
  rw [hcompl]
  exact isLocalHomeomorph_p.isOpenMap _ hD.isOpen_compl

lemma isCoveringMap_p : IsCoveringMap p := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine isClosedMap_p.isCoveringMapOn_of_isLocalHomeomorphOn (fun L _ ↦ ?_) ?_
  · obtain ⟨y, rfl⟩ := p_surjective L
    refine (Set.toFinite ({y, negS y} : Set S)).subset fun z hz ↦ ?_
    rcases p_eq_iff.1 (Set.mem_singleton_iff.1 hz).symm with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rw [preimage_univ]
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 isLocalHomeomorph_p

/-- Two orthonormal vectors of `ℓ²`. -/
noncomputable def e0 : Hilb := lp.single 2 0 1

noncomputable def e1 : Hilb := lp.single 2 1 1

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]

lemma norm_e1 : ‖e1‖ = 1 := by simp [e1, lp.norm_single]

lemma inner_e0_e1 : inner ℝ e0 e1 = 0 := by
  simp [e0, e1, lp.inner_single_left, lp.single_apply]

lemma norm_arc (t : ℝ) : ‖Real.cos t • e0 + Real.sin t • e1‖ = 1 := by
  have h : ‖Real.cos t • e0 + Real.sin t • e1‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_e0_e1, norm_smul,
      norm_smul, norm_e0, norm_e1, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_abs (Real.cos t), sq_abs (Real.sin t), Real.cos_sq_add_sin_sq t]
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

/-- Half a great circle from `e₀` to `-e₀`. -/
noncomputable def arc : C(unitInterval, S) :=
  ⟨fun t ↦ ⟨Real.cos (Real.pi * t) • e0 + Real.sin (Real.pi * t) • e1, by
    simpa using norm_arc (Real.pi * t)⟩, by fun_prop⟩

theorem scottish_book_35 : type_of% ScottishBook35.scottish_book_35 := by
  refine ⟨fun Φ ↦ ?_⟩
  have : SimplyConnectedSpace ProjHilb := Φ.toHomotopyEquiv.simplyConnectedSpace
  have hy0 : ‖e0‖ = 1 := norm_e0
  set y0 : S := ⟨e0, by simpa using hy0⟩ with hy0def
  have harc0 : arc 0 = y0 := Subtype.ext (by simp [arc, y0])
  have harc1 : arc 1 = negS y0 := Subtype.ext (by simp [arc, y0, negS])
  set loop : C(unitInterval, ProjHilb) := ⟨fun t ↦ p (arc t), isCoveringMap_p.continuous.comp
    arc.continuous⟩ with hloop
  have h0 : loop 0 = p y0 := by simp [hloop, harc0]
  have h1 : loop 1 = p y0 := by simp [hloop, harc1, p_negS]
  have hhom : loop.HomotopicRel (Path.refl (p y0)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic (⟨loop, h0, h1⟩ : Path (p y0) (p y0)) (Path.refl _)
  have key := isCoveringMap_p.liftPath_apply_one_eq_of_homotopicRel hhom y0 h0 rfl
  have hl : arc = isCoveringMap_p.liftPath loop y0 h0 :=
    (isCoveringMap_p.eq_liftPath_iff' h0).2 ⟨rfl, harc0⟩
  have hc : ContinuousMap.const unitInterval y0 =
      isCoveringMap_p.liftPath (Path.refl (p y0)).toContinuousMap y0 rfl :=
    (isCoveringMap_p.eq_liftPath_iff'
      (show (Path.refl (p y0)).toContinuousMap 0 = p y0 from rfl)).2 ⟨rfl, rfl⟩
  rw [← hl, ← hc, harc1] at key
  have : -e0 = e0 := congrArg Subtype.val key
  have : e0 = 0 := by
    have h2 : (2 : ℝ) • e0 = 0 := by rw [two_smul]; nth_rw 1 [← this]; exact neg_add_cancel e0
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [this, norm_zero] at hy0
  exact zero_ne_one hy0

end Funktor.ScottishBook35
