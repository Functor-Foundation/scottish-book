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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UrysohnsLemma

/-!
# Lifting maps from spheres to the circle

For a real normed space `E` of rank at least `3`:

* the unit sphere is locally path-connected (a retract of `E \ {0}`), and the sphere without a point
  is contractible (`SphereLift.contractible_punct`, through the homotopy
  `SphereLift.punctHomotopy` to the antipode, built from `SphereLift.Sph.neg_ne_self`,
  `SphereLift.smul_sub_smul_ne_zero` and `SphereLift.nrm_smul_sub_smul_ne`);
* `SphereLift.exists_lift`: every continuous map from the unit sphere to the circle lifts to `ℝ`
  through `Circle.exp`; `SphereLift.exists_even_lift`: an even map has an even lift;
* `SphereLift.isPreconnected_W`: the sphere without two antipodal points is preconnected, as the
  normalization of the complement of a line (`SphereLift.isPreconnected_preimage_val_image_nrm`),
  since the points of the sphere on the line `ℝ q` are `±q`
  (`SphereLift.Sph.eq_or_eq_anti_of_mem_span`);
* `SphereLift.eq_of_two_pi_int`: a continuous function with values in `2πℤ` on a preconnected set
  is constant (`IsPreconnected.apply_eq_of_mapsTo_of_exists_notMem`: values in a set with a gap
  between any two of its points; `SphereLift.exists_mem_Ioo_ne_int_mul_two_pi`: such a gap in
  `2πℤ`), so two lifts of one map differ by a constant on a preconnected set
  (`SphereLift.sub_eq_sub_of_exp_eq`); `SphereLift.exists_lift_of_isOpen_union`: lifts on two
  open sets with preconnected nonempty intersection glue to a global lift, using
  `SphereLift.continuous_piecewise_of_isOpen` (gluing continuous functions on an open cover);
* `SphereLift.eq_of_lifts_of_exp_eq_one`: if all maps to the circle lift and `A`, `B` are closed
  preconnected sets covering the space, a continuous `ρ` with `exp (i ρ) = 1` on `A ∩ B` is
  constant on `A ∩ B`;
* `SphereLift.isConnected_inter_of_lifts`: in a connected normal space all of whose maps to the
  circle lift, two closed connected sets covering the space meet in a connected set
  (unicoherence);
* `SphereLift.exists_eq_zero_of_odd`: the Borsuk–Ulam theorem for maps to the plane, i.e. an odd
  continuous map from the unit sphere to `ℂ` has a zero. Dividing by the norm
  (`SphereLift.exists_circle_eq_div_norm`) reduces it to `SphereLift.exists_anti_ne_neg`: no map
  from the sphere to the circle is odd, since lifting it would make `-π` an integer multiple of
  `2π` (`SphereLift.neg_pi_ne_int_mul_two_pi`); `SphereLift.anti_anti`: the antipode is an
  involution.

Used for Problems 46, 123 and 135 of the Scottish Book.
-/

@[expose] public section

open Set Metric Topology

namespace SphereLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalization `v ↦ v / ‖v‖`. -/
noncomputable def nrm (v : E) : E := ‖v‖⁻¹ • v

lemma norm_nrm {v : E} (hv : v ≠ 0) : ‖nrm v‖ = 1 := by
  simp [nrm, norm_smul, hv]

lemma nrm_mem {v : E} (hv : v ≠ 0) : nrm v ∈ sphere (0 : E) 1 := by
  simp [norm_nrm hv]

lemma nrm_of_mem {x : E} (hx : x ∈ sphere (0 : E) 1) : nrm x = x := by
  have : ‖x‖ = 1 := by simpa using hx
  simp [nrm, this]

lemma eq_smul_nrm (v : E) : v = ‖v‖ • nrm v := by
  by_cases hv : v = 0
  · simp [hv]
  · simp [nrm, smul_smul, hv]

lemma continuousOn_nrm : ContinuousOn (nrm : E → E) {0}ᶜ := fun _ hv ↦
  ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv)).smul
    continuousAt_id).continuousWithinAt

variable (E) in
/-- The unit sphere as a type. -/
abbrev Sph := ↥(sphere (0 : E) 1)

omit [NormedSpace ℝ E] in
lemma Sph.ne_zero (x : Sph E) : (x : E) ≠ 0 := by
  intro h; have := x.2; rw [h] at this; simp at this

/-- The normalization retraction `E \ {0} → S`. -/
noncomputable def rN : ↥({0}ᶜ : Set E) → Sph E := fun v ↦ ⟨nrm v.1, nrm_mem v.2⟩

lemma continuous_rN : Continuous (rN (E := E)) :=
  (continuousOn_nrm.comp_continuous continuous_subtype_val fun v ↦ v.2).subtype_mk _

lemma isQuotientMap_rN : Topology.IsQuotientMap (rN (E := E)) :=
  Topology.IsQuotientMap.of_inverse (f := fun x : Sph E ↦ (⟨x.1, Sph.ne_zero x⟩ : ↥({0}ᶜ : Set E)))
    (continuous_subtype_val.subtype_mk _) continuous_rN fun x ↦ Subtype.ext (nrm_of_mem x.2)

instance : LocallyPathConnectedSpace (Sph E) :=
  have : LocallyPathConnectedSpace ↥({0}ᶜ : Set E) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  isQuotientMap_rN.locallyPathConnectedSpace

/-- The key fact for the contraction: `(1 - s) x - s q` is never a nonnegative multiple of `q`. -/
lemma ne_smul_q {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hxq : x ≠ q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) : (1 - s) • x - s • q ≠ c • q := by
  intro h
  have h1 : (1 - s) • x = (s + c) • q := by rw [add_smul, ← h]; abel
  by_cases hs1 : s = 1
  · subst hs1
    have : (1 + c) • q = 0 := by rw [← h1]; simp
    rcases smul_eq_zero.1 this with h2 | h2
    · linarith
    · rw [h2] at hq; simp at hq
  · have hpos : 0 < 1 - s := by rcases hs with ⟨-, h⟩; exact sub_pos.2 (lt_of_le_of_ne h hs1)
    have hn := congrArg norm h1
    rw [norm_smul, norm_smul, hx, hq, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg (by linarith [hs.1]), mul_one, mul_one] at hn
    apply hxq
    have := congrArg (fun v ↦ (1 - s)⁻¹ • v) h1
    simp only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at this
    rw [this, ← hn, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The sphere without a point. -/
abbrev Punct (q : Sph E) := ↥({q}ᶜ : Set (Sph E))

/-- The antipode `-q` of a point `q` of the unit sphere is different from `q`. -/
lemma Sph.neg_ne_self (q : Sph E) : -q ≠ q := fun h ↦ by
  have h2 : (2 : ℝ) • (q : E) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← congrArg Subtype.val h]; simp
  exact Sph.ne_zero q ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- For unit vectors `x ≠ q` and `s ∈ [0, 1]`, the vector `(1 - s) x - s q` is nonzero. -/
lemma smul_sub_smul_ne_zero {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hxq : x ≠ q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • x - s • q ≠ 0 := fun h ↦
  ne_smul_q hx hq hxq hs le_rfl (by rw [h, zero_smul])

/-- For unit vectors `x ≠ q` and `s ∈ [0, 1]`, the normalization of `(1 - s) x - s q` is not
`q`. -/
lemma nrm_smul_sub_smul_ne {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) (hxq : x ≠ q) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : nrm ((1 - s) • x - s • q) ≠ q := fun h ↦ by
  have e := eq_smul_nrm ((1 - s) • x - s • q)
  rw [h] at e
  exact ne_smul_q hx hq hxq hs (norm_nonneg _) e

/-- The contraction of the sphere without `q` to the antipode `-q`: at time `s` the point `x` is
sent to the normalization of `(1 - s) x - s q`. -/
noncomputable def punctHomotopy (q : Sph E) :
    ContinuousMap.Homotopy (ContinuousMap.id (Punct q))
      (ContinuousMap.const _ ⟨-q, Sph.neg_ne_self q⟩) where
  toFun p :=
    have hx : ‖(p.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.1.2
    have hq : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    have hxq : (p.2 : E) ≠ q := fun h ↦ p.2.2 (Subtype.ext h)
    ⟨⟨nrm ((1 - (p.1 : ℝ)) • (p.2 : E) - (p.1 : ℝ) • (q : E)),
      nrm_mem (smul_sub_smul_ne_zero hx hq hxq p.1.2)⟩,
      fun h ↦ nrm_smul_sub_smul_ne hx hq hxq p.1.2 (congrArg Subtype.val h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuousOn_nrm.comp_continuous (by fun_prop) fun p ↦
      smul_sub_smul_ne_zero (mem_sphere_zero_iff_norm.1 p.2.1.2)
        (mem_sphere_zero_iff_norm.1 q.2) (fun h ↦ p.2.2 (Subtype.ext h)) p.1.2
  map_zero_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [nrm_of_mem x.1.2]
  map_one_left x := by
    apply Subtype.ext; apply Subtype.ext
    simp [nrm, mem_sphere_zero_iff_norm.1 q.2]

/-- **The sphere without a point is contractible**: push everything to `-q`. -/
lemma contractible_punct (q : Sph E) : ContractibleSpace (Punct q) := by
  have : Nonempty (Punct q) := ⟨⟨-q, Sph.neg_ne_self q⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨punctHomotopy q⟩⟩

/-- Continuous maps from a punctured sphere to the circle lift to `ℝ`. -/
lemma exists_lift_punct (q : Sph E) (f : C(Punct q, Circle)) :
    ∃ g : C(Punct q, ℝ), ∀ x, Circle.exp (g x) = f x := by
  have := contractible_punct q
  have : LocallyPathConnectedSpace (Punct q) := isOpen_compl_singleton.locallyPathConnectedSpace
  obtain ⟨x0⟩ : Nonempty (Punct q) := inferInstance
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective (f x0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f x0 t0 ht0
  exact ⟨F, fun x ↦ congrFun hF x⟩

/-- If a function continuous on a preconnected set takes values in a set `T ⊆ ℝ` that misses a
point strictly between any two of its elements, then it is constant on that set. -/
lemma _root_.IsPreconnected.apply_eq_of_mapsTo_of_exists_notMem {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {h : X → ℝ} (hh : ContinuousOn h s) {T : Set ℝ}
    (hT : ∀ a ∈ T, ∀ b ∈ T, a < b → ∃ c ∈ Ioo a b, c ∉ T) (hsT : MapsTo h s T) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : h x = h y := by
  have key : ∀ {a b : X}, a ∈ s → b ∈ s → ¬ h a < h b := fun {a b} ha hb hlt ↦ by
    obtain ⟨c, hc, hcT⟩ := hT _ (hsT ha) _ (hsT hb) hlt
    obtain ⟨z, hzs, rfl⟩ :=
      (hs.image h hh).Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (Ioo_subset_Icc_self hc)
    exact hcT (hsT hzs)
  exact le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy))

/-- Between two integer multiples `n · 2π < m · 2π` lies a real number, namely `n · 2π + π`, that
is not an integer multiple of `2π`. -/
lemma exists_mem_Ioo_ne_int_mul_two_pi {n m : ℤ} (h : (n : ℝ) * (2 * Real.pi) < m * (2 * Real.pi)) :
    ∃ c ∈ Ioo ((n : ℝ) * (2 * Real.pi)) (m * (2 * Real.pi)), ∀ k : ℤ, c ≠ k * (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have hnm : n + 1 ≤ m := by exact_mod_cast (lt_of_mul_lt_mul_right h (by positivity) : (n : ℝ) < m)
  have hnm' : ((n : ℝ) + 1) * (2 * Real.pi) ≤ m * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) (by positivity)
  refine ⟨n * (2 * Real.pi) + Real.pi, ⟨by linarith, by linarith⟩, fun k hk ↦ ?_⟩
  have : ((2 * (k - n) : ℤ) : ℝ) = 1 := by
    push_cast
    nlinarith
  have : (2 * (k - n) : ℤ) = 1 := by exact_mod_cast this
  omega

/-- A continuous function with values in `2πℤ` on a preconnected set is constant. -/
lemma eq_of_two_pi_int {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {h : X → ℝ} (hh : ContinuousOn h s) (hz : ∀ x ∈ s, ∃ n : ℤ, h x = n * (2 * Real.pi))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : h x = h y := by
  refine hs.apply_eq_of_mapsTo_of_exists_notMem hh (T := {t | ∃ n : ℤ, t = n * (2 * Real.pi)})
    ?_ hz hx hy
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hlt
  obtain ⟨c, hc, hck⟩ := exists_mem_Ioo_ne_int_mul_two_pi hlt
  exact ⟨c, hc, fun ⟨k, hk⟩ ↦ hck k hk⟩

/-- Two continuous lifts through `Circle.exp` of the same map on a preconnected set differ by a
constant there. -/
lemma sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {g₁ g₂ : X → ℝ} (h₁ : ContinuousOn g₁ s) (h₂ : ContinuousOn g₂ s)
    (he : ∀ x ∈ s, Circle.exp (g₁ x) = Circle.exp (g₂ x)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    g₁ x - g₂ x = g₁ y - g₂ y := by
  refine eq_of_two_pi_int (h := fun z ↦ g₁ z - g₂ z) hs (h₁.sub h₂) (fun z hz ↦ ?_) hx hy
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he z hz)
  exact ⟨m, by linarith⟩

/-- **Gluing on an open cover.** If `X = U ∪ V` with `U`, `V` open, `g₁` is continuous on `U`,
`g₂` is continuous on `V` and they agree on `U ∩ V`, then `U.piecewise g₁ g₂` is continuous. -/
lemma continuous_piecewise_of_isOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U V : Set X} [∀ x, Decidable (x ∈ U)] (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {g₁ g₂ : X → Y} (h₁ : ContinuousOn g₁ U) (h₂ : ContinuousOn g₂ V)
    (heq : ∀ x ∈ U ∩ V, g₁ x = g₂ x) : Continuous (U.piecewise g₁ g₂) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ V
  · refine (h₂.continuousAt (hV.mem_nhds hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ ?_)
    by_cases hyU : y ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hyU, heq y ⟨hyU, hy⟩]
    · rw [piecewise_eq_of_notMem _ _ _ hyU]
  · have hxU : x ∈ U := (hUV ▸ mem_univ x).resolve_right hx
    exact (h₁.continuousAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ piecewise_eq_of_mem U g₁ _ hy)

/-- **Gluing lifts to the circle.** If `X` is covered by open sets `U`, `V` with preconnected
nonempty intersection, and `f : X → Circle` lifts continuously through `Circle.exp` on `U` and on
`V`, then `f` lifts continuously on all of `X`: on `U ∩ V` the two lifts differ by a constant in
`2πℤ`, so the lift on `V` can be shifted to agree with the lift on `U`. -/
theorem exists_lift_of_isOpen_union {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hI : IsPreconnected (U ∩ V))
    (hne : (U ∩ V).Nonempty) {f : X → Circle} {g₁ g₂ : X → ℝ} (h₁ : ContinuousOn g₁ U)
    (h₂ : ContinuousOn g₂ V) (e₁ : ∀ x ∈ U, Circle.exp (g₁ x) = f x)
    (e₂ : ∀ x ∈ V, Circle.exp (g₂ x) = f x) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, Circle.exp (g x) = f x := by
  classical
  obtain ⟨w, hw⟩ := hne
  have hconst : ∀ x ∈ U ∩ V, g₁ x = g₂ x + (g₁ w - g₂ w) := fun x hx ↦ by
    linarith [sub_eq_sub_of_exp_eq hI (h₁.mono inter_subset_left) (h₂.mono inter_subset_right)
      (fun y hy ↦ (e₁ y hy.1).trans (e₂ y hy.2).symm) hx hw]
  refine ⟨U.piecewise g₁ fun y ↦ g₂ y + (g₁ w - g₂ w), continuous_piecewise_of_isOpen hU hV hUV
    h₁ (h₂.add continuousOn_const) hconst, fun x ↦ ?_⟩
  by_cases hxU : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hxU, e₁ x hxU]
  · rw [piecewise_eq_of_notMem _ _ _ hxU, Circle.exp_add, Circle.exp_sub, e₁ w hw.1, e₂ w hw.2,
      div_self', mul_one, e₂ x ((hUV ▸ mem_univ x).resolve_left hxU)]

/-- A continuous function on the complement of a point, extended by `0` at the point, is
continuous on the complement. -/
lemma continuousOn_dite_compl_singleton {X : Type*} [TopologicalSpace X] [DecidableEq X] {q : X}
    (g : C(↥({q}ᶜ : Set X), ℝ)) :
    ContinuousOn (fun x ↦ if h : x = q then 0 else g ⟨x, h⟩) {q}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  funext x; simp [Set.domRestrict, show (x : X) ≠ q from x.2]

omit [NormedSpace ℝ E] in
lemma neg_mem_sphere {x : E} (hx : x ∈ sphere (0 : E) 1) : -x ∈ sphere (0 : E) 1 := by
  simpa using hx

/-- The antipode. -/
def anti (q : Sph E) : Sph E := ⟨-(q : E), neg_mem_sphere q.2⟩

lemma anti_ne (q : Sph E) : anti q ≠ q := by
  intro h
  have h1 : -(q : E) = q := congrArg Subtype.val h
  have : (2 : ℝ) • (q : E) = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; simp
  exact Sph.ne_zero q ((smul_eq_zero.1 this).resolve_left two_ne_zero)

omit [NormedSpace ℝ E] in
/-- The antipode is an involution. -/
@[simp] lemma anti_anti (x : Sph E) : anti (anti x) = x := Subtype.ext (neg_neg (x : E))

/-- The normalizations of the points of a preconnected set avoiding `0`, viewed in the unit
sphere, form a preconnected set. -/
lemma isPreconnected_preimage_val_image_nrm {s : Set E} (hs : IsPreconnected s)
    (h0 : (0 : E) ∉ s) : IsPreconnected ((↑) ⁻¹' (nrm '' s) : Set (Sph E)) := by
  have hsub : nrm '' s ⊆ sphere (0 : E) 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact nrm_mem fun h ↦ h0 (h ▸ hv)
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hsub]
  exact hs.image _ (continuousOn_nrm.mono (subset_compl_singleton_iff.2 h0))

/-- A point of the unit sphere on the line `ℝ q` through a point `q` of the sphere is `q` or the
antipode of `q`. -/
lemma Sph.eq_or_eq_anti_of_mem_span {x q : Sph E} (hx : (x : E) ∈ Submodule.span ℝ {(q : E)}) :
    x = q ∨ x = anti q := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hx
  have hn : |c| = 1 := by
    have := congrArg norm hc
    rwa [norm_smul, mem_sphere_zero_iff_norm.1 q.2, mul_one, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.1 x.2] at this
  rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
  · exact Or.inl (Subtype.ext (by rw [← hc, one_smul]))
  · exact Or.inr (Subtype.ext (by rw [← hc]; simp [anti]))

section Global

variable (hE : 3 ≤ Module.rank ℝ E)
include hE

lemma one_lt_rank : 1 < Module.rank ℝ E := lt_of_lt_of_le (by norm_num) hE

lemma exists_sph : Nonempty (Sph E) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (lt_of_lt_of_le zero_lt_one (one_lt_rank hE).le)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨nrm v, nrm_mem hv⟩⟩

lemma isConnected_sphere : IsConnected (sphere (0 : E) 1) := by
  have h := isConnected_compl_singleton_of_one_lt_rank (one_lt_rank hE) (0 : E)
  have : sphere (0 : E) 1 = nrm '' {0}ᶜ := by
    ext x
    constructor
    · intro hx; exact ⟨x, by intro h0; rw [h0] at hx; simp at hx, nrm_of_mem hx⟩
    · rintro ⟨v, hv, rfl⟩; exact nrm_mem hv
  rw [this]
  exact h.image _ continuousOn_nrm

lemma rank_quot_span (q : Sph E) : 1 < Module.rank ℝ (E ⧸ Submodule.span ℝ {(q : E)}) := by
  have hq0 := Sph.ne_zero q
  have h := Submodule.rank_quotient_add_rank (Submodule.span ℝ {(q : E)})
  have h1 : Module.rank ℝ (Submodule.span ℝ {(q : E)}) = 1 := by
    rw [← Module.finrank_eq_rank, finrank_span_singleton hq0]; simp
  rw [h1] at h
  by_contra hle
  push Not at hle
  have : Module.rank ℝ E ≤ 2 := by
    rw [← h]; calc Module.rank ℝ (E ⧸ Submodule.span ℝ {(q : E)}) + 1 ≤ 1 + 1 :=
          add_le_add hle le_rfl
      _ = 2 := one_add_one_eq_two
  have h32 : (3 : Cardinal) ≤ 2 := hE.trans this
  norm_num at h32

omit hE in
/-- A unit vector outside `ℝq`, normalized, avoids `±q`. -/
lemma mem_W_of_not_mem_span (q : Sph E) {v : E} (hv : v ∉ Submodule.span ℝ {(q : E)})
    (hv0 : v ≠ 0) :
    (⟨nrm v, nrm_mem hv0⟩ : Sph E) ≠ q ∧ (⟨nrm v, nrm_mem hv0⟩ : Sph E) ≠ anti q := by
  have hvL : ∀ c : ℝ, v ≠ c • (q : E) := fun c h ↦
    hv (h ▸ (Submodule.span ℝ {(q : E)}).smul_mem c (Submodule.mem_span_singleton_self _))
  refine ⟨fun h ↦ hvL ‖v‖ ?_, fun h ↦ hvL (-‖v‖) ?_⟩
  · have := congrArg Subtype.val h; simp only at this
    exact (eq_smul_nrm v).trans (by rw [this])
  · have := congrArg Subtype.val h; simp only [anti] at this
    exact (eq_smul_nrm v).trans (by rw [this, smul_neg, neg_smul])

/-- The sphere without two antipodal points is connected. -/
lemma isPreconnected_W (q : Sph E) : IsPreconnected {x : Sph E | x ≠ q ∧ x ≠ anti q} := by
  set L := Submodule.span ℝ {(q : E)}
  have hL : (0 : E) ∉ (L : Set E)ᶜ := fun h ↦ h L.zero_mem
  convert isPreconnected_preimage_val_image_nrm
    (isConnected_compl_of_one_lt_codim (rank_quot_span hE q)).isPreconnected hL using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨x, fun hx ↦ ?_, nrm_of_mem x.2⟩
    rcases Sph.eq_or_eq_anti_of_mem_span hx with h | h
    exacts [h1 h, h2 h]
  · rintro ⟨v, hv, hvx⟩
    have hv0 : v ≠ 0 := fun h ↦ hL (h ▸ hv)
    have := mem_W_of_not_mem_span q hv hv0
    rwa [show (⟨nrm v, nrm_mem hv0⟩ : Sph E) = x from Subtype.ext hvx] at this

lemma W_nonempty (q : Sph E) : ∃ x : Sph E, x ≠ q ∧ x ≠ anti q := by
  obtain ⟨v, hv⟩ := (isConnected_compl_of_one_lt_codim (rank_quot_span hE q)).nonempty
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ (Submodule.span ℝ {(q : E)}).zero_mem)
  exact ⟨_, mem_W_of_not_mem_span q hv hv0⟩

/-- **Every map from the sphere to the circle lifts to `ℝ`** (dimension at least three). -/
lemma exists_lift (f : C(Sph E, Circle)) :
    ∃ g : Sph E → ℝ, Continuous g ∧ ∀ x, Circle.exp (g x) = f x := by
  classical
  obtain ⟨q⟩ := exists_sph hE
  obtain ⟨g₁, hg₁⟩ := exists_lift_punct q (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨g₂, hg₂⟩ := exists_lift_punct (anti q) (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
  refine exists_lift_of_isOpen_union isOpen_compl_singleton isOpen_compl_singleton
    (eq_univ_of_forall fun x ↦ (em (x = q)).elim (fun h ↦ Or.inr (h ▸ (anti_ne q).symm)) Or.inl)
    (isPreconnected_W hE q) (W_nonempty hE q) (continuousOn_dite_compl_singleton g₁)
    (continuousOn_dite_compl_singleton g₂) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [show x ≠ q from hx, dite_false]; exact hg₁ ⟨x, hx⟩
  · simp only [show x ≠ anti q from hx, dite_false]; exact hg₂ ⟨x, hx⟩

omit [NormedSpace ℝ E] hE in
lemma isPreconnected_preimage_val {A : Set E} (hAS : A ⊆ sphere (0 : E) 1)
    (hA : IsPreconnected A) :
    IsPreconnected ((↑) ⁻¹' A : Set (Sph E)) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hAS]
  exact hA

end Global

lemma continuous_anti {E : Type*} [NormedAddCommGroup E] :
    Continuous (anti (E := E)) :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk _

/-- An even map from the sphere to the circle has an even lift. -/
lemma exists_even_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 3 ≤ Module.rank ℝ E) (h : C(Sph E, Circle)) (heven : ∀ x, h (anti x) = h x) :
    ∃ H : Sph E → ℝ, Continuous H ∧ (∀ x, Circle.exp (H x) = h x) ∧ ∀ x, H (anti x) = H x := by
  obtain ⟨H, hH, hHh⟩ := exists_lift hE h
  have hconn : ConnectedSpace (Sph E) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hE)
  set d : Sph E → ℝ := fun x ↦ H (anti x) - H x
  have hd : Continuous d := (hH.comp continuous_anti).sub hH
  have hz : ∀ x ∈ (univ : Set (Sph E)), ∃ n : ℤ, d x = n * (2 * Real.pi) := fun x _ ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hHh (anti x)).trans ((heven x).trans (hHh x).symm))
    exact ⟨m, by simp only [d]; linarith⟩
  have hanti2 : ∀ x : Sph E, anti (anti x) = x := fun x ↦ Subtype.ext (by simp [anti])
  obtain ⟨x0⟩ : Nonempty (Sph E) := exists_sph hE
  have hc : ∀ x, d x = d x0 := fun x ↦
    eq_of_two_pi_int isPreconnected_univ hd.continuousOn hz (mem_univ x) (mem_univ x0)
  have h0 : d x0 = 0 := by
    have := hc (anti x0)
    simp only [d, hanti2] at this
    simp only [d] at this ⊢
    linarith
  refine ⟨H, hH, hHh, fun x ↦ ?_⟩
  have := hc x
  rw [h0] at this
  simp only [d] at this
  linarith

/-- Gluing along a closed cover: if `A` and `B` are closed, `A ∪ B = univ` and a continuous `φ`
equals `y` on `A ∩ B`, then the map equal to `φ` on `A` and to `y` elsewhere is continuous. -/
lemma continuous_ite_mem_of_eqOn_inter {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {A B : Set X} [DecidablePred (· ∈ A)] (hAc : IsClosed A) (hBc : IsClosed B)
    (hAB : A ∪ B = univ) {φ : X → Z} (hφ : Continuous φ) {y : Z} (h : ∀ x ∈ A ∩ B, φ x = y) :
    Continuous fun x ↦ if x ∈ A then φ x else y := by
  rw [← continuousOn_univ, ← hAB]
  refine ContinuousOn.union_of_isClosed (hφ.continuousOn.congr fun x hx ↦ if_pos hx)
    ((continuousOn_const (c := y)).congr fun x hx ↦ ?_) hAc hBc
  by_cases hxA : x ∈ A
  · rw [if_pos hxA, h x ⟨hxA, hx⟩]
  · rw [if_neg hxA]

/-- In a preconnected space, two nonempty closed sets covering the space meet. -/
lemma nonempty_inter_of_union_eq_univ {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : A ∪ B = univ) : (A ∩ B).Nonempty := by
  simpa using isPreconnected_closed_iff.1 isPreconnected_univ A B hAc hBc hAB.symm.subset
    (by simpa using hA) (by simpa using hB)

/-- If every map to the circle lifts to `ℝ` and `A`, `B` are closed preconnected sets covering the
space, then a continuous `ρ : X → ℝ` with `exp (i ρ) = 1` on `A ∩ B` is constant on `A ∩ B`. -/
lemma eq_of_lifts_of_exp_eq_one {X : Type*} [TopologicalSpace X]
    (hlift : ∀ h : C(X, Circle), ∃ g : X → ℝ, Continuous g ∧ ∀ y, Circle.exp (g y) = h y)
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hA : IsPreconnected A)
    (hB : IsPreconnected B) (hAB : A ∪ B = univ) {ρ : X → ℝ} (hρ : Continuous ρ)
    (h1 : ∀ x ∈ A ∩ B, Circle.exp (ρ x) = 1) {c d : X} (hc : c ∈ A ∩ B) (hd : d ∈ A ∩ B) :
    ρ c = ρ d := by
  classical
  obtain ⟨g, hg, hgf⟩ := hlift ⟨_, continuous_ite_mem_of_eqOn_inter hAc hBc hAB
    (Circle.exp.continuous.comp hρ) h1⟩
  have hgB : g c = g d := eq_of_two_pi_int hB hg.continuousOn (fun x hx ↦ by
    refine Circle.exp_eq_one.1 ((hgf x).trans ?_)
    change (if x ∈ A then Circle.exp (ρ x) else 1) = 1
    split_ifs with hxA
    exacts [h1 x ⟨hxA, hx⟩, rfl]) hc.2 hd.2
  have hgA : g c - ρ c = g d - ρ d := eq_of_two_pi_int (h := fun x ↦ g x - ρ x) hA
    (hg.sub hρ).continuousOn (fun x hx ↦ by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hgf x).trans (if_pos hx))
      exact ⟨m, by linarith⟩) hc.1 hd.1
  linarith

/-- **Unicoherence from lifting**: in a connected normal space all of whose maps to the circle
lift to `ℝ`, two closed connected sets covering the space have a connected intersection. -/
theorem isConnected_inter_of_lifts {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    [ConnectedSpace Y]
    (hlift : ∀ h : C(Y, Circle), ∃ g : Y → ℝ, Continuous g ∧ ∀ y, Circle.exp (g y) = h y)
    {A B : Set Y} (hAc : IsClosed A) (hBc : IsClosed B) (hA : IsConnected A) (hB : IsConnected B)
    (hAB : A ∪ B = univ) : IsConnected (A ∩ B) := by
  have hABc : IsClosed (A ∩ B) := hAc.inter hBc
  refine ⟨nonempty_inter_of_union_eq_univ hAc hBc hA.nonempty hB.nonempty hAB, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hABc]
  intro u v hu hv hcov hdisj
  by_contra! hnp
  obtain ⟨⟨d, hdAB, hdu⟩, ⟨c, hcAB, hcv⟩⟩ := And.imp not_subset.1 not_subset.1 hnp
  have hcu : c ∈ u := (hcov hcAB).resolve_right hcv
  have hdv : d ∈ v := (hcov hdAB).resolve_left hdu
  -- Urysohn: `f = 0` on `A ∩ B ∩ u`, `f = 1` on `A ∩ B ∩ v`; then `2π f` contradicts the lemma
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (hABc.inter hu)
    (hABc.inter hv) (hdisj.mono inter_subset_right inter_subset_right)
  have key := eq_of_lifts_of_exp_eq_one hlift hAc hBc hA.isPreconnected hB.isPreconnected hAB
    (ρ := fun x ↦ 2 * Real.pi * f x) (continuous_const.mul f.continuous) (fun x hx ↦ by
      rcases hcov hx with h | h
      · simp [hf0 ⟨hx, h⟩]
      · simp [hf1 ⟨hx, h⟩, Circle.exp_two_pi]) hcAB hdAB
  simp only [hf0 ⟨hcAB, hcu⟩, hf1 ⟨hdAB, hdv⟩, Pi.zero_apply, Pi.one_apply] at key
  linarith [Real.pi_pos]

/-- `exp (i (t + π)) = -exp (i t)` on the circle. -/
lemma circleExp_add_pi (t : ℝ) : Circle.exp (t + Real.pi) = -Circle.exp t := by
  ext
  simp only [Circle.coe_exp, Circle.coe_neg, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I, mul_neg_one]

/-- `-π` is not an integer multiple of `2π`. -/
lemma neg_pi_ne_int_mul_two_pi (m : ℤ) : -Real.pi ≠ m * (2 * Real.pi) := by
  intro hm
  have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
    push_cast
    nlinarith [Real.pi_pos]
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- A continuous map to `ℂ` without zeros, divided by its norm, is a continuous map to the
circle. -/
lemma exists_circle_eq_div_norm {X : Type*} [TopologicalSpace X] {g : X → ℂ} (hg : Continuous g)
    (hne : ∀ x, g x ≠ 0) : ∃ h : C(X, Circle), ∀ x, (h x : ℂ) = g x / (‖g x‖ : ℂ) := by
  have hnorm : ∀ x, (‖g x‖ : ℂ) ≠ 0 := fun x ↦ by exact_mod_cast norm_ne_zero_iff.2 (hne x)
  exact ⟨⟨fun x ↦ ⟨g x / (‖g x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 (hne x))])⟩,
      Continuous.subtype_mk (hg.div (Complex.continuous_ofReal.comp (continuous_norm.comp hg))
        hnorm) _⟩, fun _ ↦ rfl⟩

/-- **Borsuk–Ulam theorem for maps to the circle**: no continuous map from the unit sphere of a
real normed space of rank at least `3` to the circle is odd. Otherwise a lift `H` makes
`H (-x) - H x - π` a constant `d ∈ 2πℤ`, and the antipode turns `d` into `-d - 2π`, so `d = -π`. -/
lemma exists_anti_ne_neg (hE : 3 ≤ Module.rank ℝ E) (h : C(Sph E, Circle)) :
    ∃ x, h (anti x) ≠ -h x := by
  by_contra! hodd
  obtain ⟨H, hH, hHh⟩ := exists_lift hE h
  have hconn : ConnectedSpace (Sph E) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hE)
  set d : Sph E → ℝ := fun x ↦ H (anti x) - H x - Real.pi
  have hd : Continuous d := ((hH.comp continuous_anti).sub hH).sub continuous_const
  have hz : ∀ x ∈ (univ : Set (Sph E)), ∃ n : ℤ, d x = n * (2 * Real.pi) := fun x _ ↦ by
    have h1 : Circle.exp (H (anti x)) = Circle.exp (H x + Real.pi) := by
      rw [hHh, hodd, circleExp_add_pi, hHh]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨m, by simp only [d]; linarith⟩
  obtain ⟨x0⟩ : Nonempty (Sph E) := exists_sph hE
  have hc := eq_of_two_pi_int isPreconnected_univ hd.continuousOn hz (mem_univ (anti x0))
    (mem_univ x0)
  obtain ⟨m, hm⟩ := hz x0 (mem_univ x0)
  simp only [d, anti_anti] at hc hm
  exact neg_pi_ne_int_mul_two_pi m (by linarith)

/-- **Borsuk–Ulam theorem for maps to the plane**: an odd continuous map from the unit sphere of a
real normed space of rank at least `3` to `ℂ` has a zero. Otherwise `g / ‖g‖` is an odd map to the
circle, which `exists_anti_ne_neg` rules out. -/
theorem exists_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 3 ≤ Module.rank ℝ E) (g : Sph E → ℂ) (hg : Continuous g)
    (hodd : ∀ x, g (anti x) = -g x) : ∃ x, g x = 0 := by
  by_contra! hne
  obtain ⟨h, hh⟩ := exists_circle_eq_div_norm hg hne
  obtain ⟨x, hx⟩ := exists_anti_ne_neg hE h
  refine hx ?_
  ext
  rw [Circle.coe_neg, hh, hh, hodd x, norm_neg, neg_div]

end SphereLift
