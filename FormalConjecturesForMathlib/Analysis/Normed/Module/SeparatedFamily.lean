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

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A finite-dimensional space contains few isometric subspaces

Let `E` be a real normed space of dimension `N`. Its `k`-dimensional subspaces form a family of
dimension `k * (N - k)`, and nearby subspaces are almost isometric. Hence `E` cannot contain
isometric copies of all members of a family of `k`-dimensional normed spaces that is
"`d`-dimensional" in the Banach–Mazur sense with `d > k * (N - k)`.

## Main results

* `Submodule.exists_eq_ker_of_finrank_add_one_eq`: a subspace of codimension one is the kernel of
  a nonzero linear functional.
* `LinearMap.mem_ker_iff_eq_sum_of_apply_single_ne_zero`: the kernel of a functional on `ι → K`
  not vanishing at the `i`-th basis vector is a graph over the other coordinates.
* `Submodule.exists_hyperplane_chart`: a hyperplane `V` of `ℝⁿ⁺¹` is the graph
  `{y | y i = ∑ j, a j * y j}` of a linear function with coefficients `|a j| ≤ 1` and `a i = 0`.
* `Submodule.exists_isCompl_span_image_basis`: every subspace has a complement spanned by a
  subfamily of a given basis.
* `Submodule.projection_apply_eq_add_of_mem`, `Submodule.projection_apply_sub_self_of_mem`:
  complements of a fixed subspace `W` are graphs of linear maps over another complement `U`,
  and the projection along `W` from one complement to another is described by these maps.
* `dimH_le_dimH_image_of_dist_le_mul`: a map with `dist a b ≤ K * dist (f a) (f b)` on a set
  does not decrease its Hausdorff dimension; `dimH_le_finrank_of_dist_le_mul` bounds the
  Hausdorff dimension of such a set by the dimension of the target space, and
  `dimH_le_of_forall_dimH_fiber_le` bounds it by the dimensions of countably many fibers.
* `Real.dimH_inter_ball_of_mem_interior`: near an interior point, a set in a finite-dimensional
  real normed space `E` has Hausdorff dimension `finrank ℝ E`.
* `Submodule.finrank_continuousLinearMap_of_isCompl`, `Submodule.norm_projection_apply_sub_self_le`:
  the space of graph maps `U → W` has dimension `k * (N - k)`, and the projection along `W` moves
  a complement by at most the distance of the graph maps times a constant.
* `Submodule.dimH_le_of_isCompl_of_norm_projection_sub_le`: a family of `k`-dimensional complements
  of `W` whose parameter is controlled by these projections has Hausdorff dimension at most
  `k * (N - k)`; `Submodule.dimH_le_of_norm_projection_sub_le` drops the fixed `W` by covering
  all `k`-dimensional subspaces with the finitely many charts of complements spanned by basis
  vectors.
* `LinearIsometry.exists_linearMap_bounds_of_norm_sub_le`: a linear map moving the image of one
  isometric embedding by little into the image of another induces a `(1 ± ε)`-isomorphism.
* `NormedSpace.le_mul_of_forall_le_sub_one`: under the separation hypothesis, a
  `(1 ± ε)`-isomorphism between `F s` and `F t` forces `dist s t = O(ε)`, using the rescaling bounds
  `LinearMap.norm_le_norm_inv_smul_apply` and `LinearMap.norm_inv_smul_apply_le`;
  `NormedSpace.le_mul_of_norm_sub_le_of_forall_le_sub_one` combines it with the previous item,
  and `NormedSpace.le_mul_of_norm_projection_sub_le_of_forall_le_sub_one` states the result for a
  projection onto the image of the second embedding.
* `NormedSpace.not_forall_nonempty_linearIsometry_of_separated_of_lt`: let `F t`, for `t` in a set
  `S ⊆ ℝᵈ` with nonempty interior, be `k`-dimensional normed spaces such that every linear map
  `T : F s → F t` with `‖x‖ ≤ ‖T x‖ ≤ μ ‖x‖` has `c * dist s t ≤ μ - 1`. If
  `d > k * (finrank ℝ E - k)`, then `E` does not contain isometric copies of all `F t`.
* `NormedSpace.not_forall_nonempty_linearIsometry_of_separated`: the case of hyperplanes,
  `finrank ℝ E = n + 1`, `k = n`, `d = n + 1`.

The proof: cover the `k`-dimensional subspaces by finitely many charts, one for each complement
`W` spanned by basis vectors of `E`; a subspace `V` complementary to `W` is the graph
`{u + A u | u ∈ U}` of a linear map `A : U → W` (`U` a fixed complement of `W`). Send `t` to the map
`A` of the subspace `F t ↪ E`. Maps in the same chart that are `δ`-close give, through the
projection onto `V t` along `W`, a linear `(1 + O(δ))`-isomorphism between the subspaces, so the
separation hypothesis makes `t ↦ A` injective with a Lipschitz inverse on each piece. One piece
has Hausdorff dimension `d`, while its image lies in the space `U →L[ℝ] W` of dimension
`k * (N - k)`.

This is a dimension-counting step towards the negative answer (Grünbaum 1958 for dimension `3`,
Bessaga 1958 for every finite dimension) to Mazur's question (Scottish Book, Problem 41) whether
some `3`-dimensional space contains all `2`-dimensional ones.
-/

@[expose] public section

open Set Metric Module

namespace Submodule

variable {n : ℕ}

/-- In a finite-dimensional space, a subspace of codimension one is the kernel of a nonzero linear
functional. -/
theorem exists_eq_ker_of_finrank_add_one_eq {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {V : Submodule K E}
    (hV : finrank K V + 1 = finrank K E) :
    ∃ f : Module.Dual K E, f ≠ 0 ∧ V = LinearMap.ker f := by
  have hlt : V < ⊤ := lt_top_iff_ne_top.2 fun h => by subst h; simp at hV
  obtain ⟨f, hf0, hVf⟩ := V.exists_le_ker_of_lt_top hlt
  refine ⟨f, hf0, eq_of_le_of_finrank_eq hVf ?_⟩
  have := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
  omega

/-- If a linear functional `f` on `ι → K` does not vanish at the `i`-th basis vector, its kernel
is the graph `y i = ∑ j, a j * y j` with `a j = δ i j - f (e j) / f (e i)`. -/
theorem _root_.LinearMap.mem_ker_iff_eq_sum_of_apply_single_ne_zero {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (f : Module.Dual K (ι → K)) {i : ι}
    (hi : f (Pi.single i 1) ≠ 0) (y : ι → K) :
    y ∈ LinearMap.ker f ↔
      y i = ∑ j, ((Pi.single i 1 : ι → K) j - f (Pi.single j 1) / f (Pi.single i 1)) * y j := by
  have hfy : f y = ∑ j, f (Pi.single j 1) * y j := by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext k
    simp [Pi.single_apply, eq_comm]
  have hsum : ∑ j, ((Pi.single i 1 : ι → K) j - f (Pi.single j 1) / f (Pi.single i 1)) * y j =
      y i - f y / f (Pi.single i 1) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hfy, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  rw [hsum, eq_comm, sub_eq_self, div_eq_zero_iff, or_iff_left hi, LinearMap.mem_ker]

/-- A hyperplane of `ℝⁿ⁺¹` is a graph over `n` of the coordinates, with coefficients of absolute
value at most `1`. -/
theorem exists_hyperplane_chart {V : Submodule ℝ (Fin (n + 1) → ℝ)} (hV : finrank ℝ V = n) :
    ∃ (i : Fin (n + 1)) (a : Fin (n + 1) → ℝ), a i = 0 ∧ (∀ j, |a j| ≤ 1) ∧
      ∀ y, y ∈ V ↔ y i = ∑ j, a j * y j := by
  obtain ⟨f, hf0, rfl⟩ := exists_eq_ker_of_finrank_add_one_eq (V := V) (by simp [hV])
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |f (Pi.single j 1)|)
    Finset.univ_nonempty
  have hwi : f (Pi.single i 1) ≠ 0 := fun h0 => hf0 <| (Pi.basisFun ℝ _).ext fun j => by
    simpa [h0] using hi j (Finset.mem_univ _)
  refine ⟨i, fun j => (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j -
    f (Pi.single j 1) / f (Pi.single i 1), by simp [hwi], fun j => ?_,
    LinearMap.mem_ker_iff_eq_sum_of_apply_single_ne_zero f hwi⟩
  by_cases hj : j = i
  · subst hj; simp [hwi]
  · simp only [Pi.single_apply, if_neg hj, zero_sub, abs_neg, abs_div]
    exact div_le_one_of_le₀ (hi j (Finset.mem_univ _)) (abs_nonneg _)

/-- Every subspace has a complement spanned by a subfamily of a given basis. -/
theorem exists_isCompl_span_image_basis {K E ι : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] (b : Basis ι K E) (V : Submodule K E) :
    ∃ J : Set ι, IsCompl V (span K (b '' J)) := by
  obtain ⟨s, hsV, hspan, hli⟩ := exists_linearIndependent K (V : Set E)
  have hs : LinearIndepOn K id s := hli
  obtain ⟨B, hBt, hsB, htB, hB⟩ :=
    exists_linearIndepOn_id_extension hs (subset_union_left : s ⊆ s ∪ range b)
  have hVs : span K s = V := by rw [hspan, span_eq]
  have hCb : B \ s ⊆ range b := fun x hx => (hBt hx.1).resolve_left hx.2
  refine ⟨b ⁻¹' (B \ s), ?_⟩
  rw [image_preimage_eq_of_subset hCb]
  have hBsC : B = s ∪ B \ s := (union_sdiff_cancel hsB).symm
  constructor
  · rw [← hVs]
    rw [hBsC] at hB
    exact ((linearIndepOn_id_union_iff disjoint_sdiff_right).1 hB).2.2
  · rw [codisjoint_iff, ← hVs, ← span_union, ← hBsC, eq_top_iff, ← b.span_eq]
    exact span_le.2 fun x hx => htB (subset_union_right hx)

section Graph

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {V V' W U : Submodule R E}

/-- If `V` and `U` are both complements of `W`, then `V` is the graph of a linear map `U → W`:
on `U`, the projection onto `V` along `W` is `u ↦ u + A u`, where `A u` is the `W`-component
of the projection. -/
theorem projection_apply_eq_add_of_mem (hV : IsCompl V W) (hU : IsCompl W U) {u : E}
    (hu : u ∈ U) : V.projection W hV u = u + W.projection U hU (V.projection W hV u) := by
  have hmem : V.projection W hV u - u ∈ W := by
    have := W.neg_mem (sub_projection_mem hV u)
    rwa [neg_sub] at this
  have h := projection_apply_of_mem_left hU hmem
  rw [map_sub, projection_apply_of_mem_right hU hu, sub_zero] at h
  rw [h]
  abel

/-- Two complements `V`, `V'` of `W` seen as graphs over a third complement `U`: for `v ∈ V`,
the projection of `v` onto `V'` along `W` differs from `v` by the difference of the two graph
maps at the `U`-component of `v`. -/
theorem projection_apply_sub_self_of_mem (hV : IsCompl V W) (hV' : IsCompl V' W)
    (hU : IsCompl W U) {v : E} (hv : v ∈ V) :
    V'.projection W hV' v - v =
      W.projection U hU (V'.projection W hV' (U.projection W hU.symm v)) -
        W.projection U hU (V.projection W hV (U.projection W hU.symm v)) := by
  set u := U.projection W hU.symm v
  have huU : u ∈ U := projection_apply_mem hU.symm v
  have hw : W.projection U hU v ∈ W := projection_apply_mem hU v
  have hvuw : v = u + W.projection U hU v :=
    (projection_add_projection_eq_self hU.symm v).symm
  have hP : ∀ {V'' : Submodule R E} (h : IsCompl V'' W),
      V''.projection W h v = u + W.projection U hU (V''.projection W h u) := fun h => by
    conv_lhs => rw [hvuw]
    rw [map_add, projection_apply_of_mem_right h hw, add_zero,
      ← projection_apply_eq_add_of_mem h hU huU]
  have hvv : V.projection W hV v = v := projection_apply_of_mem_left hV hv
  rw [hP hV']
  conv_lhs => arg 2; rw [← hvv, hP hV]
  abel

end Graph

end Submodule

/-- If `dist a b ≤ K * dist (f a) (f b)` on `s`, then `f` does not decrease the Hausdorff
dimension of `s`. -/
theorem dimH_le_dimH_image_of_dist_le_mul {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {s : Set X} {K : NNReal} (h : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ K * dist (f a) (f b)) :
    dimH s ≤ dimH (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  have : Nonempty X := ⟨x⟩
  have hinj : InjOn f s := fun a ha b hb hab => by
    have := h a ha b hb
    rw [hab, dist_self, mul_zero] at this
    exact dist_le_zero.mp this
  have hlip : LipschitzOnWith K (Function.invFunOn f s) (f '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hinj.leftInvOn_invFunOn ha, hinj.leftInvOn_invFunOn hb]
    exact h a ha b hb
  calc dimH s = dimH (Function.invFunOn f s '' (f '' s)) := by
        rw [hinj.invFunOn_image subset_rfl]
    _ ≤ dimH (f '' s) := hlip.dimH_image_le

/-- If `dist a b ≤ K * dist (g a) (g b)` on `s` for a map `g` into a finite-dimensional real
normed space `G`, then the Hausdorff dimension of `s` is at most `finrank ℝ G`. -/
theorem dimH_le_finrank_of_dist_le_mul {X G : Type*} [MetricSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {g : X → G} {s : Set X} {K : NNReal}
    (h : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ K * dist (g a) (g b)) : dimH s ≤ finrank ℝ G :=
  (dimH_le_dimH_image_of_dist_le_mul h).trans <|
    (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank G)

/-- If `x` is an interior point of a set `S` in a finite-dimensional real normed space `E`, then
for every `r > 0` the set `S ∩ ball x r` has Hausdorff dimension `finrank ℝ E`. -/
theorem Real.dimH_inter_ball_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {x : E} (hx : x ∈ interior S) {r : ℝ}
    (hr : 0 < r) : dimH (S ∩ ball x r) = finrank ℝ E :=
  Real.dimH_of_mem_nhds (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hx) (ball_mem_nhds _ hr))

/-- If every fiber `{t ∈ s | f t = i}` of a map `f` to a countable type has Hausdorff dimension at
most `m`, then so does `s`. -/
theorem dimH_le_of_forall_dimH_fiber_le {X ι : Type*} [EMetricSpace X] [Countable ι] {s : Set X}
    (f : X → ι) {m : ENNReal} (h : ∀ i, dimH {t | t ∈ s ∧ f t = i} ≤ m) : dimH s ≤ m :=
  calc dimH s ≤ dimH (⋃ i, {t | t ∈ s ∧ f t = i}) :=
        dimH_mono fun t ht => mem_iUnion.2 ⟨f t, ht, rfl⟩
    _ = ⨆ i, dimH {t | t ∈ s ∧ f t = i} := dimH_iUnion _
    _ ≤ m := iSup_le h

namespace Submodule

/- ### Charts of subspaces complementary to a fixed subspace -/

section Charts

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {V V' W U : Submodule 𝕜 E}

/-- If `V` and `U` are both complements of `W` in a finite-dimensional space, then the space of
continuous linear maps `U → W` has dimension `finrank V * (finrank E - finrank V)`. -/
theorem finrank_continuousLinearMap_of_isCompl (hV : IsCompl V W) (hU : IsCompl W U) :
    finrank 𝕜 (U →L[𝕜] W) = finrank 𝕜 V * (finrank 𝕜 E - finrank 𝕜 V) := by
  have h1 := finrank_add_eq_of_isCompl hU
  have h2 := finrank_add_eq_of_isCompl hV
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap,
    show finrank 𝕜 U = finrank 𝕜 V by omega, show finrank 𝕜 W = finrank 𝕜 E - finrank 𝕜 V by omega]

/-- Two complements `V`, `V'` of `W`, seen as graphs of the maps `A, A' : U → W` over a third
complement `U`: for `v ∈ V`, the projection onto `V'` along `W` moves `v` by at most
`‖πU‖ * dist A A' * ‖v‖`, where `πU` is the projection onto `U` along `W`. -/
theorem norm_projection_apply_sub_self_le (hV : IsCompl V W) (hV' : IsCompl V' W)
    (hU : IsCompl W U) {v : E} (hv : v ∈ V) :
    ‖V'.projection W hV' v - v‖ ≤
      ‖LinearMap.toContinuousLinearMap (U.subtype ∘ₗ U.projectionOnto W hU.symm)‖ *
        dist (LinearMap.toContinuousLinearMap (W.projectionOnto U hU ∘ₗ V.projection W hV ∘ₗ
            U.subtype))
          (LinearMap.toContinuousLinearMap (W.projectionOnto U hU ∘ₗ V'.projection W hV' ∘ₗ
            U.subtype)) * ‖v‖ := by
  set π := LinearMap.toContinuousLinearMap (U.subtype ∘ₗ U.projectionOnto W hU.symm)
  set A := LinearMap.toContinuousLinearMap (W.projectionOnto U hU ∘ₗ V.projection W hV ∘ₗ
    U.subtype)
  set A' := LinearMap.toContinuousLinearMap (W.projectionOnto U hU ∘ₗ V'.projection W hV' ∘ₗ
    U.subtype)
  have h : V'.projection W hV' v - v = ((A' - A) (U.projectionOnto W hU.symm v) : E) := by
    rw [projection_apply_sub_self_of_mem hV hV' hU hv]
    rfl
  rw [h, dist_comm, dist_eq_norm]
  calc ‖((A' - A) (U.projectionOnto W hU.symm v) : E)‖
      ≤ ‖A' - A‖ * ‖U.projectionOnto W hU.symm v‖ := (A' - A).le_opNorm _
    _ ≤ ‖A' - A‖ * (‖π‖ * ‖v‖) := by gcongr; exact π.le_opNorm v
    _ = ‖π‖ * ‖A' - A‖ * ‖v‖ := by ring

end Charts

/-- Let `V t`, for `t` in a set `s` of a metric space, be `k`-dimensional complements of a fixed
subspace `W` of a finite-dimensional real normed space `E`. If `dist a b ≤ C * ε` whenever the
projection onto `V b` along `W` moves each `v ∈ V a` by at most `ε * ‖v‖`, then
`dimH s ≤ k * (finrank ℝ E - k)`: `t ↦ V t` is controlled by the graph maps `U → W` of `V t`
over a complement `U` of `W`. -/
theorem dimH_le_of_isCompl_of_norm_projection_sub_le {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : X → Submodule ℝ E}
    {W : Submodule ℝ E} {s : Set X} {k : ℕ} {C : ℝ} (hcompl : ∀ t ∈ s, IsCompl (V t) W)
    (hk : ∀ t ∈ s, finrank ℝ (V t) = k)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ (hb : IsCompl (V b) W) (ε : ℝ), 0 ≤ ε →
      (∀ v ∈ V a, ‖(V b).projection W hb v - v‖ ≤ ε * ‖v‖) → dist a b ≤ C * ε) :
    dimH s ≤ (k * (finrank ℝ E - k) : ℕ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  classical
  obtain ⟨U, hU⟩ := exists_isCompl W
  let g : X → (U →L[ℝ] W) := fun t => if hV : IsCompl (V t) W then
    LinearMap.toContinuousLinearMap (W.projectionOnto U hU ∘ₗ (V t).projection W hV ∘ₗ U.subtype)
    else 0
  set K₀ := ‖LinearMap.toContinuousLinearMap (U.subtype ∘ₗ U.projectionOnto W hU.symm)‖
  rw [← hk t₀ ht₀, ← finrank_continuousLinearMap_of_isCompl (hcompl t₀ ht₀) hU]
  refine dimH_le_finrank_of_dist_le_mul (g := g) (K := Real.toNNReal (C * K₀))
    fun a ha b hb => ?_
  refine (h a ha b hb (hcompl b hb) (K₀ * dist (g a) (g b)) (by positivity) fun v hv => ?_).trans ?_
  · simp only [g, dif_pos (hcompl a ha), dif_pos (hcompl b hb)]
    exact norm_projection_apply_sub_self_le (hcompl a ha) (hcompl b hb) hU hv
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

/-- Let `V t`, for `t` in a set `s` of a metric space, be `k`-dimensional subspaces of a
finite-dimensional real normed space `E`. If `dist a b ≤ C * ε` whenever, for some complement `W`
of `V b`, the projection onto `V b` along `W` moves each `v ∈ V a` by at most `ε * ‖v‖`, then
`dimH s ≤ k * (finrank ℝ E - k)`: cover `s` by finitely many charts, one for each complement `W`
spanned by vectors of a basis of `E`. -/
theorem dimH_le_of_norm_projection_sub_le {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : X → Submodule ℝ E} {s : Set X} {k : ℕ}
    {C : ℝ} (hk : ∀ t ∈ s, finrank ℝ (V t) = k)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ (W : Submodule ℝ E) (hb : IsCompl (V b) W) (ε : ℝ), 0 ≤ ε →
      (∀ v ∈ V a, ‖(V b).projection W hb v - v‖ ≤ ε * ‖v‖) → dist a b ≤ C * ε) :
    dimH s ≤ (k * (finrank ℝ E - k) : ℕ) := by
  classical
  choose J hJ using fun t => exists_isCompl_span_image_basis (Module.finBasis ℝ E) (V t)
  exact dimH_le_of_forall_dimH_fiber_le J fun J₀ =>
    dimH_le_of_isCompl_of_norm_projection_sub_le (fun t ht => ht.2 ▸ hJ t)
      (fun t ht => hk t ht.1) fun a ha b hb => h a ha.1 b hb.1 _

end Submodule

namespace LinearIsometry

variable {F G E : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `e : F → E` and `e' : G → E` be linear isometries and `P` a linear map sending the
image of `e` into the image of `e'` and moving each `e x` by at most `ε * ‖x‖`. Then `P` induces
a linear map `T : F → G` with `(1 - ε) * ‖x‖ ≤ ‖T x‖ ≤ (1 + ε) * ‖x‖`. -/
theorem exists_linearMap_bounds_of_norm_sub_le (e : F →ₗᵢ[ℝ] E) (e' : G →ₗᵢ[ℝ] E)
    (P : E →ₗ[ℝ] E) (hP : ∀ x, P (e x) ∈ LinearMap.range e'.toLinearMap) {ε : ℝ}
    (hε : ∀ x, ‖P (e x) - e x‖ ≤ ε * ‖x‖) :
    ∃ T : F →ₗ[ℝ] G, (∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖) ∧ ∀ x, ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  choose T hT using hP
  have hTx : ∀ x, ‖T x‖ = ‖P (e x)‖ := fun x => by rw [← e'.norm_map]; exact congrArg _ (hT x)
  have hinj : Function.Injective e' := e'.injective
  simp only [LinearIsometry.coe_toLinearMap] at hT
  have hadd : ∀ x y, T (x + y) = T x + T y := fun x y =>
    hinj (by rw [map_add, hT, hT, hT, map_add, map_add])
  have hsmul : ∀ (a : ℝ) x, T (a • x) = a • T x := fun a x =>
    hinj (by rw [map_smul, hT, hT, map_smul, map_smul])
  let T' : F →ₗ[ℝ] G := { toFun := T, map_add' := hadd, map_smul' := hsmul }
  refine ⟨T', fun x => ?_, fun x => ?_⟩
  · have h := norm_le_insert' (e x) (P (e x))
    rw [e.norm_map] at h
    rw [show T' x = T x from rfl, hTx]
    linarith [hε x, norm_sub_rev (e x) (P (e x))]
  · have h := norm_le_insert' (P (e x)) (e x)
    rw [e.norm_map] at h
    rw [show T' x = T x from rfl, hTx]
    linarith [hε x]

end LinearIsometry

namespace LinearMap

variable {F G : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G] (T : F →ₗ[ℝ] G)

/-- If `a * ‖x‖ ≤ ‖T x‖` for all `x` with `0 < a`, then `a⁻¹ • T` does not decrease norms. -/
theorem norm_le_norm_inv_smul_apply {a : ℝ} (ha : 0 < a) (h : ∀ x, a * ‖x‖ ≤ ‖T x‖) (x : F) :
    ‖x‖ ≤ ‖(a⁻¹ • T) x‖ := by
  rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha),
    le_inv_mul_iff₀ ha]
  exact h x

/-- If `‖T x‖ ≤ b * ‖x‖` for all `x` and `0 < a`, then `‖(a⁻¹ • T) x‖ ≤ (b / a) * ‖x‖`. -/
theorem norm_inv_smul_apply_le {a b : ℝ} (ha : 0 < a) (h : ∀ x, ‖T x‖ ≤ b * ‖x‖) (x : F) :
    ‖(a⁻¹ • T) x‖ ≤ b / a * ‖x‖ := by
  rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha),
    inv_mul_le_iff₀ ha, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  exact h x

end LinearMap

namespace NormedSpace

variable {n : ℕ}

/-- Suppose every linear map `T : F → G` with `‖x‖ ≤ ‖T x‖ ≤ μ * ‖x‖` forces `c * D ≤ μ - 1`.
If some `T` satisfies `(1 - ε) * ‖x‖ ≤ ‖T x‖ ≤ (1 + ε) * ‖x‖` and `D ≤ 2`, then
`D ≤ (4 / c + 4) * ε`. -/
theorem le_mul_of_forall_le_sub_one {F G : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {c D ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hD : D ≤ 2) (T : F →ₗ[ℝ] G) (hlow : ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖)
    (hup : ∀ x, ‖T x‖ ≤ (1 + ε) * ‖x‖)
    (hsep : ∀ (T : F →ₗ[ℝ] G) (μ : ℝ),
      (∀ x, ‖x‖ ≤ ‖T x‖) → (∀ x, ‖T x‖ ≤ μ * ‖x‖) → c * D ≤ μ - 1) :
    D ≤ (4 / c + 4) * ε := by
  have h4c : 0 ≤ 4 / c := by positivity
  by_cases hsmall : ε ≤ 1 / 2
  · have hpos : 0 < 1 - ε := by linarith
    have h := hsep ((1 - ε)⁻¹ • T) ((1 + ε) / (1 - ε)) (T.norm_le_norm_inv_smul_apply hpos hlow)
      (T.norm_inv_smul_apply_le hpos hup)
    have hμ : (1 + ε) / (1 - ε) - 1 ≤ 4 * ε := by
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    have : D ≤ 4 / c * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    nlinarith
  · nlinarith

/-- Let `e : F → E` and `e' : G → E` be linear isometries and `P` a linear map sending the image
of `e` into the image of `e'` and moving each `e x` by at most `ε * ‖x‖`. If every linear map
`T : F → G` with `‖x‖ ≤ ‖T x‖ ≤ μ * ‖x‖` forces `c * D ≤ μ - 1`, and `D ≤ 2`, then
`D ≤ (4 / c + 4) * ε`. -/
theorem le_mul_of_norm_sub_le_of_forall_le_sub_one {F G E : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c D ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hD : D ≤ 2) (e : F →ₗᵢ[ℝ] E)
    (e' : G →ₗᵢ[ℝ] E) (P : E →ₗ[ℝ] E) (hP : ∀ x, P (e x) ∈ LinearMap.range e'.toLinearMap)
    (hPε : ∀ x, ‖P (e x) - e x‖ ≤ ε * ‖x‖)
    (hsep : ∀ (T : F →ₗ[ℝ] G) (μ : ℝ),
      (∀ x, ‖x‖ ≤ ‖T x‖) → (∀ x, ‖T x‖ ≤ μ * ‖x‖) → c * D ≤ μ - 1) :
    D ≤ (4 / c + 4) * ε := by
  obtain ⟨T, hlow, hup⟩ := e.exists_linearMap_bounds_of_norm_sub_le e' P hP hPε
  exact le_mul_of_forall_le_sub_one hc hε hD T hlow hup hsep

/-- Let `e : F → E` and `e' : G → E` be linear isometries with images `V` and `V'`, and `W` a
complement of `V'`. If the projection onto `V'` along `W` moves each `v ∈ V` by at most
`ε * ‖v‖`, every linear map `T : F → G` with `‖x‖ ≤ ‖T x‖ ≤ μ * ‖x‖` forces `c * D ≤ μ - 1`, and
`D ≤ 2`, then `D ≤ (4 / c + 4) * ε`. -/
theorem le_mul_of_norm_projection_sub_le_of_forall_le_sub_one {F G E : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c D ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (hD : D ≤ 2) {V V' W : Submodule ℝ E} (e : F →ₗᵢ[ℝ] E) (e' : G →ₗᵢ[ℝ] E)
    (hV : V = LinearMap.range e.toLinearMap) (hV' : V' = LinearMap.range e'.toLinearMap)
    (hW : IsCompl V' W) (hPε : ∀ v ∈ V, ‖V'.projection W hW v - v‖ ≤ ε * ‖v‖)
    (hsep : ∀ (T : F →ₗ[ℝ] G) (μ : ℝ),
      (∀ x, ‖x‖ ≤ ‖T x‖) → (∀ x, ‖T x‖ ≤ μ * ‖x‖) → c * D ≤ μ - 1) :
    D ≤ (4 / c + 4) * ε := by
  refine le_mul_of_norm_sub_le_of_forall_le_sub_one hc hε hD e e' (V'.projection W hW)
    (fun x => hV' ▸ Submodule.projection_apply_mem _ _) (fun x => ?_) hsep
  simpa only [LinearIsometry.norm_map] using hPε (e x) (hV ▸ ⟨x, rfl⟩)

/-- A finite-dimensional real normed space `E` does not contain isometric copies of all members
of a family `F t` of `k`-dimensional spaces, indexed by a set `S ⊆ ℝᵈ` with nonempty interior and
`d > k * (dim E - k)`, that is separated in the Banach–Mazur sense: every linear map
`T : F s → F t` with `‖x‖ ≤ ‖T x‖ ≤ μ * ‖x‖` has `c * dist s t ≤ μ - 1`.

The `k`-dimensional subspaces of `E` form a family of dimension `k * (dim E - k)` (charts: graphs
of linear maps `U → W` for complements `W` spanned by basis vectors), and nearby subspaces are
almost isometric. -/
theorem not_forall_nonempty_linearIsometry_of_separated_of_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k d : ℕ}
    (hd : k * (finrank ℝ E - k) < d)
    (F : (Fin d → ℝ) → Type*) [∀ t, NormedAddCommGroup (F t)] [∀ t, NormedSpace ℝ (F t)]
    (hF : ∀ t, finrank ℝ (F t) = k) {S : Set (Fin d → ℝ)} (hS : (interior S).Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, ∀ (T : F s →ₗ[ℝ] F t) (μ : ℝ),
      (∀ x, ‖x‖ ≤ ‖T x‖) → (∀ x, ‖T x‖ ≤ μ * ‖x‖) → c * dist s t ≤ μ - 1) :
    ¬ ∀ t ∈ S, Nonempty (F t →ₗᵢ[ℝ] E) := by
  intro hemb
  classical
  let emb : ∀ t, t ∈ S → (F t →ₗᵢ[ℝ] E) := fun t ht => (hemb t ht).some
  let V : (Fin d → ℝ) → Submodule ℝ E := fun t =>
    if h : t ∈ S then LinearMap.range (emb t h).toLinearMap else ⊥
  have hV : ∀ t (ht : t ∈ S), V t = LinearMap.range (emb t ht).toLinearMap :=
    fun t ht => dif_pos ht
  have hle : dimH (S ∩ ball hS.some 1) ≤ (k * (finrank ℝ E - k) : ℕ) := by
    refine Submodule.dimH_le_of_norm_projection_sub_le (V := V) (C := 4 / c + 4) (fun t ht => by
        rw [hV t ht.1, LinearMap.finrank_range_of_inj (emb t ht.1).injective, hF])
      fun s hs t ht W hb ε hε hPε => ?_
    refine le_mul_of_norm_projection_sub_le_of_forall_le_sub_one hc hε ?_ (emb s hs.1)
      (emb t ht.1) (hV s hs.1) (hV t ht.1) hb hPε (hsep s hs.1 t ht.1)
    linarith [mem_ball.1 hs.2, mem_ball.1 ht.2, dist_triangle_right s t hS.some]
  rw [Real.dimH_inter_ball_of_mem_interior hS.some_mem one_pos, Module.finrank_fin_fun] at hle
  exact hd.not_ge (by exact_mod_cast hle)

/-- An `(n + 1)`-dimensional real normed space `E` does not contain isometric copies of all members
of a family `F t` of `n`-dimensional spaces, indexed by a set `S ⊆ ℝⁿ⁺¹` with nonempty interior,
that is separated in the Banach–Mazur sense: every linear map `T : F s → F t` with
`‖x‖ ≤ ‖T x‖ ≤ μ * ‖x‖` has `c * dist s t ≤ μ - 1`. -/
theorem not_forall_nonempty_linearIsometry_of_separated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : finrank ℝ E = n + 1)
    (F : (Fin (n + 1) → ℝ) → Type*) [∀ t, NormedAddCommGroup (F t)] [∀ t, NormedSpace ℝ (F t)]
    (hF : ∀ t, finrank ℝ (F t) = n) {S : Set (Fin (n + 1) → ℝ)} (hS : (interior S).Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, ∀ (T : F s →ₗ[ℝ] F t) (μ : ℝ),
      (∀ x, ‖x‖ ≤ ‖T x‖) → (∀ x, ‖T x‖ ≤ μ * ‖x‖) → c * dist s t ≤ μ - 1) :
    ¬ ∀ t ∈ S, Nonempty (F t →ₗᵢ[ℝ] E) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  refine not_forall_nonempty_linearIsometry_of_separated_of_lt (k := n) ?_ F hF hS hc hsep
  rw [hE, Nat.add_sub_cancel_left, mul_one]
  exact Nat.lt_succ_self n

end NormedSpace
