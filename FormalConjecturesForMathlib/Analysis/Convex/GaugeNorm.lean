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

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Normed spaces from symmetric convex bodies, and almost isometries of polytopes

A symmetric convex body `K` in a real normed space `E` (convex, symmetric, bounded, a
neighbourhood of `0`) defines a new norm on `E`, the gauge (Minkowski functional) of `K`.

## Main definitions

* `SymmetricConvexBody E`: bundled symmetric convex bodies.
* `SymmetricConvexBody.Space K`: a type synonym for `E` with the norm `gauge K`, as a
  `NormedAddCommGroup` and a real `NormedSpace`.
* `SymmetricConvexBody.ofConvexHull`: the body `convexHull (range V)` of a finite symmetric family
  of points.

## Main results

* `SymmetricConvexBody.norm_le_one_iff`: the closed unit ball of `K.Space` is `closure K`.
* `convexHull_add_mul_norm_sub_le`: if a linear functional `ψ` satisfies
  `ψ (V j) + κ * ‖V j - u‖ ≤ 1` at every point `V j`, the same holds on `convexHull (range V)`.
  For a vertex `u = V k` with `ψ u = 1` this quantifies that `u` is an exposed point.
* `exists_norm_sub_le_of_mem_image`: the convex hull form of the next result. Its steps are
  `LinearMap.exists_ge_of_mem_convexHull` (a linear functional on a convex hull is dominated by
  its values at the points of the family) and `norm_smul_sub_le_of_add_mul_norm_sub_le` (the
  scaling estimate: `t + κ * ‖z - u‖ ≤ 1` and `1 ≤ μ * t` force `μ • z` to be close to `u`).
* `exists_norm_sub_le_of_gauge`: let `T` be a linear map with
  `gauge P x ≤ gauge Q (T x) ≤ μ * gauge P x` between the gauges of the polytopes
  `P = convexHull (range W)` and `Q = convexHull (range V)`. Then every exposed vertex `V k` of `Q`
  is `(μ - 1) * (M + κ⁻¹)`-close to the image `T (W j)` of a vertex of `P`. This is the first step
  of the classical argument that almost isometric polygons have almost equal vertices. Its steps
  are `gauge_convexHull_le_iff_mem_smul` (sublevel sets of the gauge of a polytope),
  `gauge_convexHull_apply_le_one` (the points of the family lie in the unit sublevel set) and
  `LinearMap.injective_of_gauge_le_gauge` (a linear map that does not shrink a gauge is injective).
-/

@[expose] public section

open Set Filter Topology Pointwise

noncomputable section

/-- A symmetric convex body in a real normed space: a convex, symmetric (`-K = K`), bounded
neighbourhood of `0`. -/
structure SymmetricConvexBody (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying set. -/
  carrier : Set E
  convex : Convex ℝ carrier
  neg_mem : ∀ x ∈ carrier, -x ∈ carrier
  isBounded : Bornology.IsBounded carrier
  mem_nhds : carrier ∈ 𝓝 (0 : E)

namespace SymmetricConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SymmetricConvexBody E)

theorem balanced : Balanced ℝ K.carrier :=
  (balanced_iff_neg_mem K.convex).2 fun x hx => K.neg_mem x hx

theorem absorbent : Absorbent ℝ K.carrier := absorbent_nhds_zero K.mem_nhds

theorem gauge_eq_zero_iff {x : E} : gauge K.carrier x = 0 ↔ x = 0 :=
  gauge_eq_zero K.absorbent ((NormedSpace.isVonNBounded_iff ℝ).2 K.isBounded)

/-- `E` with the norm given by the gauge of `K`. -/
@[nolint unusedArguments]
def Space (_K : SymmetricConvexBody E) : Type _ := E

instance : AddCommGroup K.Space := inferInstanceAs (AddCommGroup E)

instance : Module ℝ K.Space := inferInstanceAs (Module ℝ E)

/-- The identity map `E → K.Space`, as a linear equivalence. -/
def equiv : E ≃ₗ[ℝ] K.Space := LinearEquiv.refl ℝ E

instance : Norm K.Space := ⟨fun x => gauge K.carrier (K.equiv.symm x)⟩

theorem norm_def (x : K.Space) : ‖x‖ = gauge K.carrier (K.equiv.symm x) := rfl

@[simp]
theorem norm_equiv (x : E) : ‖K.equiv x‖ = gauge K.carrier x := rfl

/-- The gauge of a symmetric convex body is a norm. -/
theorem core : NormedSpace.Core ℝ K.Space where
  norm_nonneg _ := gauge_nonneg _
  norm_smul c x := gauge_smul K.balanced c (K.equiv.symm x)
  norm_triangle x y := gauge_add_le K.convex K.absorbent (K.equiv.symm x) (K.equiv.symm y)
  norm_eq_zero_iff x := by
    rw [norm_def, K.gauge_eq_zero_iff]
    exact K.equiv.symm.map_eq_zero_iff

instance : NormedAddCommGroup K.Space := .ofCore K.core

instance : NormedSpace ℝ K.Space := .ofCore K.core

theorem finrank_space : Module.finrank ℝ K.Space = Module.finrank ℝ E :=
  K.equiv.finrank_eq.symm

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ K.Space :=
  K.equiv.finiteDimensional

/-- The closed unit ball of `K.Space` is the closure of `K`. -/
theorem norm_le_one_iff (x : E) : ‖K.equiv x‖ ≤ 1 ↔ x ∈ closure K.carrier :=
  gauge_le_one_iff_mem_closure K.convex K.mem_nhds

/-- The symmetric convex body `convexHull (range V)` of a finite symmetric family `V` whose convex
hull is a neighbourhood of `0`. -/
def ofConvexHull {ι : Type*} [Finite ι] (V : ι → E) (hneg : ∀ i, ∃ j, V j = -V i)
    (h0 : convexHull ℝ (range V) ∈ 𝓝 (0 : E)) : SymmetricConvexBody E where
  carrier := convexHull ℝ (range V)
  convex := convex_convexHull ℝ _
  neg_mem x hx := by
    have hsub : -range V ⊆ range V := by
      rintro _ ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hneg i
      exact ⟨j, by rw [hj, hi, neg_neg]⟩
    have : -x ∈ convexHull ℝ (-range V) := by
      rw [convexHull_neg]
      exact Set.neg_mem_neg.2 hx
    exact convexHull_mono hsub this
  isBounded := (Set.finite_range V).isCompact_convexHull (𝕜 := ℝ) |>.isBounded
  mem_nhds := h0

@[simp]
theorem ofConvexHull_carrier {ι : Type*} [Finite ι] (V : ι → E) (hneg) (h0) :
    (ofConvexHull V hneg h0).carrier = convexHull ℝ (range V) := rfl

end SymmetricConvexBody

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `ψ (V j) + κ * ‖V j - u‖ ≤ 1` at every point of a family `V`, then the same bound holds on
the convex hull of `V`. -/
theorem convexHull_add_mul_norm_sub_le {ι : Type*} (V : ι → E) (ψ : E →ₗ[ℝ] ℝ) (u : E) {κ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ j, ψ (V j) + κ * ‖V j - u‖ ≤ 1) {z : E}
    (hz : z ∈ convexHull ℝ (range V)) : ψ z + κ * ‖z - u‖ ≤ 1 := by
  have hconv : ConvexOn ℝ univ fun z => ψ z + κ * ‖z - u‖ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hxy : a • x + b • y - u = a • (x - u) + b • (y - u) := by
      have hu : u = a • u + b • u := by rw [← add_smul, hab, one_smul]
      rw [smul_sub, smul_sub]
      conv_lhs => rw [hu]
      abel
    have hn : ‖a • x + b • y - u‖ ≤ a * ‖x - u‖ + b * ‖y - u‖ := by
      rw [hxy]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hn hκ]
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hconv.exists_ge_of_mem_convexHull (subset_univ _) hz
  exact hj.trans (h j)

/-- The convex hull of a family bounded by `M` is bounded by `M`. -/
theorem norm_le_of_mem_convexHull {ι : Type*} (V : ι → E) {M : ℝ} (hM : ∀ j, ‖V j‖ ≤ M) {z : E}
    (hz : z ∈ convexHull ℝ (range V)) : ‖z‖ ≤ M := by
  have : convexHull ℝ (range V) ⊆ Metric.closedBall 0 M :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; simpa using hM j) (convex_closedBall 0 M)
  simpa using this hz

/-- A linear functional on the convex hull of a family is dominated by its values on the family:
for `x ∈ convexHull (range V)` some `ψ (V j)` is at least `ψ x`. -/
theorem LinearMap.exists_ge_of_mem_convexHull {ι : Type*} (ψ : E →ₗ[ℝ] ℝ) {V : ι → E} {x : E}
    (hx : x ∈ convexHull ℝ (Set.range V)) : ∃ j, ψ x ≤ ψ (V j) := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
    (ψ.convexOn convex_univ).exists_ge_of_mem_convexHull (subset_univ _) hx
  exact ⟨j, hj⟩

/-- **The scaling estimate behind almost isometries.** If `t + κ * ‖z - u‖ ≤ 1`, `1 ≤ μ * t` and
`‖z‖ ≤ M` with `0 < μ` and `0 < κ`, then `μ • z` is `(μ - 1) * (M + κ⁻¹)`-close to `u`. -/
theorem norm_smul_sub_le_of_add_mul_norm_sub_le {z u : E} {t μ κ M : ℝ} (hμ : 0 < μ) (hκ : 0 < κ)
    (ht : t + κ * ‖z - u‖ ≤ 1) (hμt : 1 ≤ μ * t) (hzM : ‖z‖ ≤ M) :
    ‖μ • z - u‖ ≤ (μ - 1) * (M + κ⁻¹) := by
  have hκz0 : 0 ≤ κ * ‖z - u‖ := mul_nonneg hκ.le (norm_nonneg _)
  have ht0 : 0 < t := by nlinarith
  have hμ1 : 0 ≤ μ - 1 := by nlinarith
  -- `κ * ‖z - u‖ ≤ 1 - t ≤ μ - 1`, since `μ * (μ + t - 2) ≥ (μ - 1) ^ 2 ≥ 0`
  have hz : ‖z - u‖ ≤ (μ - 1) * κ⁻¹ := by
    rw [le_mul_inv_iff₀ hκ]
    nlinarith [sq_nonneg (μ - 1)]
  calc ‖μ • z - u‖ = ‖(μ - 1) • z + (z - u)‖ := by rw [sub_smul, one_smul]; congr 1; abel
    _ ≤ (μ - 1) * ‖z‖ + ‖z - u‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hμ1]
    _ ≤ (μ - 1) * M + (μ - 1) * κ⁻¹ := by gcongr
    _ = (μ - 1) * (M + κ⁻¹) := by ring

/-- **Exposed vertices move little under almost isometries (convex hull form).** Let `T` map every
`W j` into `μ • convexHull (range V)`, and let the vertex `u = V k` lie in the image of
`convexHull (range W)`. If `ψ` exposes `u` with modulus `κ` (`ψ u = 1` and
`ψ (V j) + κ * ‖V j - u‖ ≤ 1`), then some `T (W j)` is `(μ - 1) * (M + κ⁻¹)`-close to `u`. -/
theorem exists_norm_sub_le_of_mem_image {ι ι' : Type*} (V : ι → E) (W : ι' → E) (T : E →ₗ[ℝ] E)
    (ψ : E →ₗ[ℝ] ℝ) {k : ι} {μ κ M : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hψk : ψ (V k) = 1)
    (hψ : ∀ j, ψ (V j) + κ * ‖V j - V k‖ ≤ 1) (hM : ∀ j, ‖V j‖ ≤ M)
    (hTW : ∀ j, T (W j) ∈ μ • convexHull ℝ (range V))
    (hV : V k ∈ T '' convexHull ℝ (range W)) :
    ∃ j, ‖T (W j) - V k‖ ≤ (μ - 1) * (M + κ⁻¹) := by
  rw [LinearMap.image_convexHull, ← range_comp] at hV
  obtain ⟨j, hj⟩ := ψ.exists_ge_of_mem_convexHull hV
  obtain ⟨z, hz, hzW⟩ := hTW j
  refine ⟨j, ?_⟩
  rw [← hzW]
  refine norm_smul_sub_le_of_add_mul_norm_sub_le hμ hκ
    (convexHull_add_mul_norm_sub_le V ψ (V k) hκ.le hψ hz) ?_ (norm_le_of_mem_convexHull V hM hz)
  simpa [hψk, ← hzW] using hj

/-- For the gauge of a closed convex neighbourhood `P` of `0`: `gauge P x ≤ r ↔ x ∈ r • P`. -/
theorem gauge_le_iff_mem_smul {P : Set E} (hc : Convex ℝ P) (hP : IsClosed P) (h0 : P ∈ 𝓝 0)
    {r : ℝ} (hr : 0 < r) {x : E} : gauge P x ≤ r ↔ x ∈ r • P := by
  have key : gauge P (r⁻¹ • x) ≤ 1 ↔ r⁻¹ • x ∈ P := by
    rw [gauge_le_one_iff_mem_closure hc h0, hP.closure_eq]
  rw [gauge_smul_of_nonneg (inv_nonneg.2 hr.le), smul_eq_mul, inv_mul_le_iff₀ hr, mul_one] at key
  rw [key, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']

/-- The gauge of the convex hull of a finite family `V` whose convex hull is a neighbourhood of `0`
is at most `r > 0` exactly on `r • convexHull (range V)`. -/
theorem gauge_convexHull_le_iff_mem_smul {ι : Type*} [Finite ι] (V : ι → E)
    (h0 : convexHull ℝ (range V) ∈ 𝓝 (0 : E)) {r : ℝ} (hr : 0 < r) {x : E} :
    gauge (convexHull ℝ (range V)) x ≤ r ↔ x ∈ r • convexHull ℝ (range V) :=
  gauge_le_iff_mem_smul (convex_convexHull ℝ _)
    ((Set.finite_range V).isCompact_convexHull (𝕜 := ℝ)).isClosed h0 hr

/-- The points of a family have gauge at most `1` with respect to its convex hull. -/
theorem gauge_convexHull_apply_le_one {ι : Type*} (V : ι → E) (j : ι) :
    gauge (convexHull ℝ (range V)) (V j) ≤ 1 :=
  gauge_le_one_of_mem (subset_convexHull ℝ _ (mem_range_self j))

/-- A linear map `T` with `gauge P x ≤ gauge Q (T x)` is injective when `P` is a bounded
neighbourhood of `0`. -/
theorem LinearMap.injective_of_gauge_le_gauge {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) {P : Set E} {Q : Set F} (hP0 : P ∈ 𝓝 (0 : E))
    (hPb : Bornology.IsVonNBounded ℝ P) (h : ∀ x, gauge P x ≤ gauge Q (T x)) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have := h x
  rw [hx, gauge_zero] at this
  exact (gauge_eq_zero (absorbent_nhds_zero hP0) hPb).1 (le_antisymm this (gauge_nonneg _))

/-- **Exposed vertices move little under almost isometries (gauge form).** Let
`P = convexHull (range W)` and `Q = convexHull (range V)` be neighbourhoods of `0` in a
finite-dimensional space (finite families), and let `T` be linear with
`gauge P x ≤ gauge Q (T x) ≤ μ * gauge P x`. If `ψ` exposes the vertex `V k` of `Q` with modulus
`κ` and `‖V j‖ ≤ M`, then some `T (W j)` is `(μ - 1) * (M + κ⁻¹)`-close to `V k`. -/
theorem exists_norm_sub_le_of_gauge [FiniteDimensional ℝ E] {ι ι' : Type*} [Finite ι] [Finite ι']
    (V : ι → E) (W : ι' → E) (hV0 : convexHull ℝ (range V) ∈ 𝓝 (0 : E))
    (hW0 : convexHull ℝ (range W) ∈ 𝓝 (0 : E)) (T : E →ₗ[ℝ] E) {μ : ℝ} (hμ : 0 < μ)
    (h₁ : ∀ x, gauge (convexHull ℝ (range W)) x ≤ gauge (convexHull ℝ (range V)) (T x))
    (h₂ : ∀ x, gauge (convexHull ℝ (range V)) (T x) ≤ μ * gauge (convexHull ℝ (range W)) x)
    (ψ : E →ₗ[ℝ] ℝ) {k : ι} {κ M : ℝ} (hκ : 0 < κ) (hψk : ψ (V k) = 1)
    (hψ : ∀ j, ψ (V j) + κ * ‖V j - V k‖ ≤ 1) (hM : ∀ j, ‖V j‖ ≤ M) :
    ∃ j, ‖T (W j) - V k‖ ≤ (μ - 1) * (M + κ⁻¹) := by
  refine exists_norm_sub_le_of_mem_image V W T ψ hμ hκ hψk hψ hM (fun j => ?_) ?_
  · exact (gauge_convexHull_le_iff_mem_smul V hV0 hμ).1
      ((h₂ (W j)).trans (mul_le_of_le_one_right hμ.le (gauge_convexHull_apply_le_one W j)))
  · have hinj := T.injective_of_gauge_le_gauge hW0 ((NormedSpace.isVonNBounded_iff ℝ).2
      ((Set.finite_range W).isCompact_convexHull (𝕜 := ℝ)).isBounded) h₁
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) (V k)
    have hle : gauge (convexHull ℝ (range W)) x ≤ 1 :=
      (h₁ x).trans (by rw [hx]; exact gauge_convexHull_apply_le_one V k)
    exact ⟨x, by simpa using (gauge_convexHull_le_iff_mem_smul W hW0 one_pos).1 hle, hx⟩

end Polytope

end
