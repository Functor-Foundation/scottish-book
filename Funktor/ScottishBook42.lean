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
import FormalConjectures.ScottishBook.«42»
import FormalConjecturesForMathlib.Topology.FixedPoint.Tychonoff

/-!
# Scottish Book Problem 42: continuous maps of convex bodies have a fixed point

Proof of `ScottishBook42.scottish_book_42`, by support functions and our Schauder–Tychonoff theorem
(`Brouwer.tychonoff_fixed_point` in the library), written in our words. A nonempty compact convex
`X` in the ball of radius `r` is determined by its support function `h_X(u) = max_{x ∈ X} ⟪u, x⟫` on
the unit sphere (separation); `|h_X - h_Y| ≤ d_H(X, Y)`, and `h` of the Minkowski combination
`a X + b Y` is `a h_X + b h_Y`. The family of such sets is compact in the Hausdorff metric (a closed
subset of the compact hyperspace of the ball), so `X ↦ h_X` is a homeomorphism onto a compact convex
set of continuous functions on the sphere, where the conjugated map has a fixed point. This is the
route of Zarichnyi's Second Edition Commentary (the Rådström–Hörmander embedding, then Schauder).
The same argument restricted to a closed class `E` closed under Minkowski combinations gives
Mazur's Theorem printed under the problem (`scottish_book_42_mazur`).
-/

open ScottishBook42

namespace Funktor.ScottishBook42

open Metric Set TopologicalSpace
open scoped InnerProductSpace Pointwise

variable {n : ℕ}

/-- The support function of a set. -/
noncomputable def supp (L : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x ↦ ⟪u, x⟫_ℝ) '' L)

section Supp

variable {L M : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n)}

lemma le_supp (hL : IsCompact L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ L) :
    ⟪u, x⟫_ℝ ≤ supp L u :=
  le_csSup (hL.image (continuous_const.inner continuous_id)).bddAbove ⟨x, hx, rfl⟩

lemma supp_le (hne : L.Nonempty) {c : ℝ} (h : ∀ x ∈ L, ⟪u, x⟫_ℝ ≤ c) : supp L u ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma exists_supp (hL : IsCompact L) (hne : L.Nonempty) : ∃ x ∈ L, ⟪u, x⟫_ℝ = supp L u := by
  have hm := (hL.image (continuous_const.inner continuous_id (f := fun _ ↦ u))).sSup_mem
    (hne.image (fun x ↦ ⟪u, x⟫_ℝ))
  obtain ⟨x, hx, hxeq⟩ := hm
  exact ⟨x, hx, hxeq⟩

lemma supp_le_supp_add (hL : IsCompact L) (hLne : L.Nonempty) (hM : IsCompact M)
    (hMne : M.Nonempty) (hu : ‖u‖ = 1) : supp L u ≤ supp M u + hausdorffDist L M := by
  refine supp_le hLne fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hM.exists_infDist_eq_dist hMne x
  have h1 : infDist x M ≤ hausdorffDist L M := infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hLne hMne hL.isBounded hM.isBounded)
  have h2 : ⟪u, x - y⟫_ℝ ≤ dist x y := by
    rw [dist_eq_norm]
    calc ⟪u, x - y⟫_ℝ ≤ ‖u‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ = ‖x - y‖ := by rw [hu, one_mul]
  have h3 := le_supp (u := u) hM hy
  rw [inner_sub_right] at h2
  linarith

lemma abs_supp_sub_le (hL : IsCompact L) (hLne : L.Nonempty) (hM : IsCompact M)
    (hMne : M.Nonempty) (hu : ‖u‖ = 1) : |supp L u - supp M u| ≤ hausdorffDist L M := by
  have h1 := supp_le_supp_add hL hLne hM hMne hu
  have h2 := supp_le_supp_add hM hMne hL hLne hu
  rw [hausdorffDist_comm] at h2
  rw [abs_le]
  constructor <;> linarith

lemma supp_lipschitz {r : ℝ} (hL : IsCompact L) (hLne : L.Nonempty) (hLr : L ⊆ closedBall 0 r)
    (u v : EuclideanSpace ℝ (Fin n)) : supp L u ≤ supp L v + r * ‖u - v‖ := by
  refine supp_le hLne fun x hx ↦ ?_
  have hx' : ‖x‖ ≤ r := by simpa using hLr hx
  have h1 : ⟪u - v, x⟫_ℝ ≤ ‖u - v‖ * ‖x‖ := real_inner_le_norm _ _
  have h2 := le_supp (u := v) hL hx
  rw [inner_sub_left] at h1
  nlinarith [norm_nonneg (u - v)]

end Supp

variable {r : ℝ}

/-- The support function as a continuous function on the unit sphere. -/
noncomputable def Φ (hr : 0 ≤ r) (X : ConvexSubsets n r) :
    C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) where
  toFun u := supp (X.1 : Set (EuclideanSpace ℝ (Fin n))) u
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := r.toNNReal) fun u v ↦ ?_).continuous
    have h1 := supp_lipschitz X.1.isCompact X.1.nonempty X.2.2 (u : EuclideanSpace ℝ (Fin n)) v
    have h2 := supp_lipschitz X.1.isCompact X.1.nonempty X.2.2 (v : EuclideanSpace ℝ (Fin n)) u
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal r hr, abs_le]
    rw [norm_sub_rev] at h2
    constructor <;> linarith

lemma Φ_apply (hr : 0 ≤ r) (X : ConvexSubsets n r) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Φ hr X u = supp (X.1 : Set (EuclideanSpace ℝ (Fin n))) u := rfl

lemma continuous_Φ (hr : 0 ≤ r) : Continuous (Φ (n := n) hr) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, NonemptyCompacts.dist_eq]
  refine (ContinuousMap.dist_le hausdorffDist_nonneg).mpr fun u ↦ ?_
  rw [Real.dist_eq, Φ_apply, Φ_apply]
  exact abs_supp_sub_le X.1.isCompact X.1.nonempty Y.1.isCompact Y.1.nonempty
    (mem_sphere_zero_iff_norm.mp u.2)

lemma subset_of_Φ_eq (hr : 0 ≤ r) {X Y : ConvexSubsets n r} (h : Φ hr X = Φ hr Y) :
    (X.1 : Set (EuclideanSpace ℝ (Fin n))) ⊆ Y.1 := by
  intro x hx
  by_contra hxY
  obtain ⟨f, c, hfY, hfx⟩ := geometric_hahn_banach_closed_point Y.2.1 Y.1.isCompact.isClosed hxY
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), ∀ z, ⟪w, z⟫_ℝ = f z :=
    ⟨_, fun z ↦ InnerProductSpace.toDual_symm_apply⟩
  have hw0 : w ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := Y.1.nonempty
    have h1 := hfY y hy
    have h2 : f y = 0 := by rw [← hw, h0, inner_zero_left]
    have h3 : f x = 0 := by rw [← hw, h0, inner_zero_left]
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  have hsuppY : supp (Y.1 : Set (EuclideanSpace ℝ (Fin n))) u ≤ ‖w‖⁻¹ * c := by
    refine supp_le Y.1.nonempty fun y hy ↦ ?_
    rw [inner_smul_left, hw]
    simp only [conj_trivial]
    exact mul_le_mul_of_nonneg_left (hfY y hy).le (by positivity)
  have hX := le_supp (u := u) X.1.isCompact hx
  rw [inner_smul_left, hw] at hX
  simp only [conj_trivial] at hX
  have heq := congrArg (fun φ ↦ φ ⟨u, hu⟩) h
  simp only [Φ_apply] at heq
  rw [heq] at hX
  have : ‖w‖⁻¹ * c < ‖w‖⁻¹ * f x := mul_lt_mul_of_pos_left hfx (by positivity)
  linarith

lemma injective_Φ (hr : 0 ≤ r) : Function.Injective (Φ (n := n) hr) := fun _ _ h ↦
  Subtype.ext (NonemptyCompacts.ext (subset_antisymm (subset_of_Φ_eq hr h)
    (subset_of_Φ_eq hr h.symm)))

lemma isClosed_convex : IsClosed {L : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
    Convex ℝ (L : Set (EuclideanSpace ℝ (Fin n)))} := by
  refine isClosed_of_closure_subset fun L hL ↦ ?_
  intro x hx y hy a b ha hb hab
  rw [← L.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM, hLM⟩ := Metric.mem_closure_iff.mp hL (ε / 3) (by positivity)
  rw [NonemptyCompacts.dist_eq] at hLM
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty M.nonempty
    L.isCompact.isBounded M.isCompact.isBounded
  obtain ⟨x', hx', hxx'⟩ := exists_dist_lt_of_hausdorffDist_lt hx hLM hfin
  obtain ⟨y', hy', hyy'⟩ := exists_dist_lt_of_hausdorffDist_lt hy hLM hfin
  have hz' : a • x' + b • y' ∈ (M : Set (EuclideanSpace ℝ (Fin n))) := hM hx' hy' ha hb hab
  rw [hausdorffDist_comm] at hLM
  obtain ⟨w, hw, hzw⟩ := exists_dist_lt_of_hausdorffDist_lt hz' hLM
    (by rwa [hausdorffEDist_comm])
  refine ⟨w, hw, ?_⟩
  have hd : dist (a • x + b • y) (a • x' + b • y') ≤ a * dist x x' + b * dist y y' := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show a • x + b • y - (a • x' + b • y') = a • (x - x') + b • (y - y') by
        simp only [smul_sub]; abel]
    calc ‖a • (x - x') + b • (y - y')‖ ≤ ‖a • (x - x')‖ + ‖b • (y - y')‖ := norm_add_le _ _
      _ = a * ‖x - x'‖ + b * ‖y - y'‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc dist (a • x + b • y) w ≤ dist (a • x + b • y) (a • x' + b • y') +
        dist (a • x' + b • y') w := dist_triangle _ _ _
    _ < ε := by nlinarith

lemma isCompact_convexSubsets (r : ℝ) : IsCompact (ConvexSubsets n r) := by
  have h1 := NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
  refine h1.of_isClosed_subset ?_ fun L hL ↦ hL.2
  have : ConvexSubsets n r = {L : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) |
      Convex ℝ (L : Set (EuclideanSpace ℝ (Fin n)))} ∩
      {L | (L : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall 0 r} := rfl
  rw [this]
  exact isClosed_convex.inter (NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closedBall)

/-- The Minkowski combination `a X + b Y`. -/
noncomputable def combo (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (X Y : ConvexSubsets n r) : ConvexSubsets n r := by
  refine ⟨⟨⟨(fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ a • p.1 + b • p.2) ''
    ((X.1 : Set _) ×ˢ (Y.1 : Set _)), (X.1.isCompact.prod Y.1.isCompact).image (by fun_prop)⟩,
    (X.1.nonempty.prod Y.1.nonempty).image _⟩, ?_, ?_⟩
  · rintro _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩ s t hs ht hst
    refine ⟨⟨s • x₁ + t • x₂, s • y₁ + t • y₂⟩, ⟨X.2.1 hx₁ hx₂ hs ht hst, Y.2.1 hy₁ hy₂ hs ht hst⟩,
      ?_⟩
    simp only [smul_add, smul_smul]
    module
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx' : ‖x‖ ≤ r := by simpa using X.2.2 hx
    have hy' : ‖y‖ ≤ r := by simpa using Y.2.2 hy
    rw [mem_closedBall_zero_iff]
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]

lemma Φ_combo (hr : 0 ≤ r) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (X Y : ConvexSubsets n r) : Φ hr (combo a b ha hb hab X Y) = a • Φ hr X + b • Φ hr Y := by
  ext u
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Φ_apply]
  apply le_antisymm
  · refine supp_le ((X.1.nonempty.prod Y.1.nonempty).image _) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := le_supp (u := (u : EuclideanSpace ℝ (Fin n))) X.1.isCompact hx
    have h2 := le_supp (u := (u : EuclideanSpace ℝ (Fin n))) Y.1.isCompact hy
    nlinarith
  · obtain ⟨x, hx, hx'⟩ := exists_supp (u := (u : EuclideanSpace ℝ (Fin n))) X.1.isCompact
      X.1.nonempty
    obtain ⟨y, hy, hy'⟩ := exists_supp (u := (u : EuclideanSpace ℝ (Fin n))) Y.1.isCompact
      Y.1.nonempty
    have := le_supp (u := (u : EuclideanSpace ℝ (Fin n)))
      (combo a b ha hb hab X Y).1.isCompact (x := a • x + b • y) ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx', hy'] at this
    exact this

theorem scottish_book_42 : type_of% ScottishBook42.scottish_book_42 := by
  intro n r hr f hf
  have : CompactSpace (ConvexSubsets n r) :=
    isCompact_iff_compactSpace.mp (isCompact_convexSubsets r)
  set K := range (Φ (n := n) hr)
  have hKc : IsCompact K := isCompact_range (continuous_Φ hr)
  have hKconv : Convex ℝ K := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ a b ha hb hab
    exact ⟨combo a b ha hb hab X Y, Φ_combo hr a b ha hb hab X Y⟩
  have hKne : K.Nonempty := by
    refine ⟨_, ⟨⟨⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty 0⟩, convex_singleton 0,
      by simpa using hr⟩, rfl⟩⟩
  let e : ConvexSubsets n r ≃ₜ K :=
    ((continuous_Φ hr).subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective _ (injective_Φ hr))
  have he : ∀ X, (e X : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) = Φ hr X := fun X ↦ rfl
  classical
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →
      C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    fun φ ↦ if h : φ ∈ K then Φ hr (f (e.symm ⟨φ, h⟩)) else φ
  have hgK : ∀ φ : K, g φ = Φ hr (f (e.symm φ)) := fun φ ↦ by simp [g, φ.2]
  have hgcont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun φ : K ↦ Φ hr (f (e.symm φ)) := funext hgK
    rw [this]
    exact (continuous_Φ hr).comp (hf.comp e.symm.continuous)
  have hgmaps : MapsTo g K K := fun φ hφ ↦ by
    rw [show g φ = Φ hr (f (e.symm ⟨φ, hφ⟩)) from hgK ⟨φ, hφ⟩]
    exact mem_range_self _
  obtain ⟨φ, hφK, hfix⟩ := Brouwer.tychonoff_fixed_point hKne hKc hKconv hgcont hgmaps
  refine ⟨e.symm ⟨φ, hφK⟩, injective_Φ hr ?_⟩
  have h1 := hgK ⟨φ, hφK⟩
  rw [hfix.eq] at h1
  rw [← h1, ← he, e.apply_symm_apply]

lemma coe_combo (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (X Y : ConvexSubsets n r) :
    ((combo a b ha hb hab X Y).1 : Set (EuclideanSpace ℝ (Fin n))) =
      a • (X.1 : Set (EuclideanSpace ℝ (Fin n))) + b • (Y.1 : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z
  simp only [Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨a • x, ⟨x, hx, rfl⟩, b • y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩

/-- Mazur's Theorem (stated in the Book under Problem 42), by the same embedding restricted to the
closed class `E`. -/
theorem scottish_book_42_mazur : type_of% ScottishBook42.scottish_book_42.variants.mazur := by
  intro n r E hne hcomb hlim f hf
  obtain ⟨X₀, hX₀⟩ := hne
  have hr : 0 ≤ r := nonempty_closedBall.mp (X₀.1.nonempty.mono X₀.2.2)
  have hcl : IsClosed E := isSeqClosed_iff_isClosed.mp fun A X hA hX ↦ hlim A X hA hX
  have : CompactSpace (ConvexSubsets n r) :=
    isCompact_iff_compactSpace.mp (isCompact_convexSubsets r)
  have : CompactSpace E := isCompact_iff_compactSpace.mp hcl.isCompact
  let Ψ : E → C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) := fun X ↦ Φ hr X.1
  have hΨc : Continuous Ψ := (continuous_Φ hr).comp continuous_subtype_val
  have hΨi : Function.Injective Ψ := fun X Y h ↦ Subtype.ext (injective_Φ hr h)
  set K := range Ψ
  have hKc : IsCompact K := isCompact_range hΨc
  have hKconv : Convex ℝ K := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ a b ha hb hab
    obtain ⟨C, hC, hCeq⟩ := hcomb X.1 X.2 Y.1 Y.2 a ⟨ha, by linarith⟩
    have hC' : C = combo a b ha hb hab X.1 Y.1 := by
      apply Subtype.ext; apply NonemptyCompacts.ext
      rw [hCeq, coe_combo, show 1 - a = b by linarith]
    refine ⟨⟨C, hC⟩, ?_⟩
    simp only [Ψ, hC']
    exact Φ_combo hr a b ha hb hab X.1 Y.1
  have hKne : K.Nonempty := ⟨_, ⟨⟨X₀, hX₀⟩, rfl⟩⟩
  let e : E ≃ₜ K := (hΨc.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofInjective _ hΨi)
  have he : ∀ X, (e X : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) = Ψ X := fun _ ↦ rfl
  classical
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →
      C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    fun φ ↦ if h : φ ∈ K then Ψ (f (e.symm ⟨φ, h⟩)) else φ
  have hgK : ∀ φ : K, g φ = Ψ (f (e.symm φ)) := fun φ ↦ by simp [g, φ.2]
  have hgcont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun φ : K ↦ Ψ (f (e.symm φ)) := funext hgK
    rw [this]
    exact hΨc.comp (hf.comp e.symm.continuous)
  have hgmaps : MapsTo g K K := fun φ hφ ↦ by
    rw [show g φ = Ψ (f (e.symm ⟨φ, hφ⟩)) from hgK ⟨φ, hφ⟩]
    exact mem_range_self _
  obtain ⟨φ, hφK, hfix⟩ := Brouwer.tychonoff_fixed_point hKne hKc hKconv hgcont hgmaps
  refine ⟨e.symm ⟨φ, hφK⟩, hΨi ?_⟩
  have h1 := hgK ⟨φ, hφK⟩
  rw [hfix.eq] at h1
  rw [← h1, ← he, e.apply_symm_apply]

end Funktor.ScottishBook42
