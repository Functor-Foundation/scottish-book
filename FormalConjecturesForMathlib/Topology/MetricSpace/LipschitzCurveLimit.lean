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

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc

/-!
# Limits of Lipschitz curves with prescribed image

`exists_subseq_tendsto_lipschitzWith_image_Icc_eq`: if `K`-Lipschitz curves `p m` on `[0, 1]` stay
in a compact set and approximate a closed set `R` in both directions (every point of the curve is
`ε m`-close to `R`, every point of `R` is `δ m`-close to the curve, `ε m, δ m → 0`), then a
subsequence converges pointwise on `[0, 1]` to a `K`-Lipschitz curve whose image is exactly `R`.
This is the Arzelà–Ascoli step shared by the Lipschitz parametrization of sets of bounded variation
(`BoundedVariationOn.exists_lipschitzWith_image_Icc_eq`) and the existence of a shortest curve with
given image (`exists_continuousOn_image_Icc_eq_eVariationOn_le`), Problem 93 of the Scottish Book.

## Main results

* `Metric.mem_closure_of_infDist_le_of_tendsto`, `Metric.mem_closure_of_tendsto_of_exists_dist_le`:
  closure membership from distances tending to zero, along any nontrivial filter.
* `BoundedContinuousFunction.exists_subseq_tendsto_lipschitzWith`: Arzelà–Ascoli for `K`-Lipschitz
  maps from a compact metric space into a compact set; the limit is again `K`-Lipschitz.
* `BoundedContinuousFunction.mem_range_of_tendsto_of_exists_dist_le`: a point approached by
  uniformly convergent maps on a compact space is a value of the limit.
* `Set.IccExtend_image_Icc`, `LipschitzWith.IccExtend`: the extension `IccExtend h f` maps
  `[a, b]` onto the range of `f` and keeps the Lipschitz constant of `f`.
* `exists_subseq_tendsto_lipschitzWith_image_Icc_eq`: the limit curve with prescribed image.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [MetricSpace E]

/-- A point whose distance to `s` is bounded by a quantity tending to zero lies in the closure
of `s`. -/
theorem Metric.mem_closure_of_infDist_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : E} {s : Set E} (hs : s.Nonempty) {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    (h : ∀ᶠ i in l, infDist x s ≤ a i) : x ∈ closure s :=
  (mem_closure_iff_infDist_zero hs).2 (le_antisymm (ge_of_tendsto ha h) infDist_nonneg)

/-- If `u i → y` and every `u i` lies within `ε i` of `s`, where `ε i → 0`, then `y` lies in the
closure of `s`. -/
theorem Metric.mem_closure_of_tendsto_of_exists_dist_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → E} {y : E} {s : Set E} {ε : ι → ℝ} (hu : Tendsto u l (𝓝 y))
    (hε : Tendsto ε l (𝓝 0)) (h : ∀ i, ∃ x ∈ s, dist (u i) x ≤ ε i) : y ∈ closure s := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  obtain ⟨x, hx, -⟩ := h i₀
  refine mem_closure_of_infDist_le_of_tendsto ⟨x, hx⟩
    (by simpa using (hu.dist (tendsto_const_nhds (x := y))).add hε)
    (Eventually.of_forall fun i ↦ ?_)
  obtain ⟨x, hx, hd⟩ := h i
  calc infDist y s ≤ infDist (u i) s + dist y (u i) := infDist_le_infDist_add_dist
    _ ≤ dist (u i) y + ε i := by
      rw [dist_comm y, add_comm]; gcongr; exact (infDist_le_dist_of_mem hx).trans hd

/-- **Arzelà–Ascoli for Lipschitz maps.** `K`-Lipschitz bounded continuous maps from a compact
metric space into a compact set `S` have a uniformly convergent subsequence, and its limit is
`K`-Lipschitz. -/
theorem BoundedContinuousFunction.exists_subseq_tendsto_lipschitzWith {X : Type*}
    [MetricSpace X] [CompactSpace X] {S : Set E} (hS : IsCompact S) {K : ℝ≥0} {f : ℕ → X →ᵇ E}
    (hf : ∀ m, LipschitzWith K (f m)) (hfS : ∀ m x, f m x ∈ S) :
    ∃ G : X →ᵇ E, LipschitzWith K G ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (f ∘ φ) atTop (𝓝 G) := by
  have heq : Equicontinuous ((↑) : range f → X → E) := by
    apply (LipschitzWith.uniformEquicontinuous _ K _).equicontinuous
    rintro ⟨g, m, rfl⟩
    exact hf m
  obtain ⟨G, -, φ, hφ, hlim⟩ :=
    (BoundedContinuousFunction.arzela_ascoli S hS (range f) (by rintro _ x ⟨m, rfl⟩; exact hfS m x)
      heq).tendsto_subseq (fun m ↦ subset_closure (mem_range_self m))
  have hev : ∀ x, Tendsto (fun m ↦ f (φ m) x) atTop (𝓝 (G x)) := fun x ↦
    (((continuous_apply x).comp BoundedContinuousFunction.continuous_coe).tendsto G).comp hlim
  exact ⟨G, LipschitzWith.of_dist_le_mul fun x y ↦
    le_of_tendsto' ((hev x).dist (hev y)) fun m ↦ (hf (φ m)).dist_le_mul x y, φ, hφ, hlim⟩

/-- If bounded continuous maps `f i` on a compact space converge uniformly to `G` and each `f i`
passes within `δ i` of `x`, where `δ i → 0`, then `x` is a value of `G`. -/
theorem BoundedContinuousFunction.mem_range_of_tendsto_of_exists_dist_le {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] {l : Filter ι} [l.NeBot] {f : ι → X →ᵇ E}
    {G : X →ᵇ E} (hf : Tendsto f l (𝓝 G)) {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0)) {x : E}
    (h : ∀ i, ∃ t, dist (f i t) x ≤ δ i) : x ∈ range G := by
  refine (isCompact_range G.continuous).isClosed.closure_subset <|
    mem_closure_of_tendsto_of_exists_dist_le tendsto_const_nhds
      (by simpa using hδ.add (tendsto_iff_dist_tendsto_zero.1 hf)) fun i ↦ ?_
  obtain ⟨t, ht⟩ := h i
  refine ⟨G t, mem_range_self t, ?_⟩
  calc dist x (G t) ≤ dist x (f i t) + dist (f i t) (G t) := dist_triangle _ _ _
    _ ≤ δ i + dist (f i) G := by
      gcongr
      · rwa [dist_comm]
      · exact dist_coe_le_dist _

/-- The extension `IccExtend h f` of a map `f` on `[a, b]` maps `[a, b]` onto the range of `f`. -/
theorem Set.IccExtend_image_Icc {α β : Type*} [LinearOrder α] {a b : α} (h : a ≤ b)
    (f : Icc a b → β) : IccExtend h f '' Icc a b = range f := by
  conv_lhs => rw [← Subtype.range_coe (s := Icc a b), ← range_comp]
  exact congrArg range (funext (IccExtend_val h f))

/-- The extension `IccExtend h f` of a `K`-Lipschitz map `f` on `[a, b]` is `K`-Lipschitz. -/
protected theorem LipschitzWith.IccExtend {a b : ℝ} (h : a ≤ b) {K : ℝ≥0} {f : Icc a b → E}
    (hf : LipschitzWith K f) : LipschitzWith K (IccExtend h f) := by
  have h' := hf.comp (LipschitzWith.projIcc h)
  rwa [mul_one] at h'

/-- **Arzelà–Ascoli for curves.** Let `p m` be `K`-Lipschitz maps which send `[0, 1]` into a compact
set `S`, into the `ε m`-neighbourhood of a closed set `R`, and pass within `δ m` of every point of
`R`, where `ε m, δ m → 0`. Then a subsequence `p (φ m)` converges pointwise on `[0, 1]` to a
`K`-Lipschitz map `q` with `q '' [0, 1] = R`. -/
theorem exists_subseq_tendsto_lipschitzWith_image_Icc_eq {S R : Set E} (hS : IsCompact S)
    (hR : IsClosed R) {K : ℝ≥0} {p : ℕ → ℝ → E} (hp : ∀ m, LipschitzWith K (p m))
    (hpS : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, p m t ∈ S) {ε δ : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ R, dist (p m t) x ≤ ε m)
    (hcov : ∀ m, ∀ x ∈ R, ∃ t ∈ Icc (0 : ℝ) 1, dist (p m t) x ≤ δ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : ℝ → E, LipschitzWith K q ∧ q '' Icc 0 1 = R ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun m ↦ p (φ m) x) atTop (𝓝 (q x)) := by
  let F : ℕ → (unitInterval →ᵇ E) := fun m ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ p m t, (hp m).continuous.comp continuous_subtype_val⟩
  have hF : ∀ m t, F m t = p m t := fun _ _ ↦ rfl
  obtain ⟨G, hGlip, φ, hφ, hlim⟩ := BoundedContinuousFunction.exists_subseq_tendsto_lipschitzWith
    hS (f := F) (fun m ↦ (hp m).restrict _) fun m x ↦ hpS m x x.2
  have hev : ∀ t : unitInterval, Tendsto (fun m ↦ F (φ m) t) atTop (𝓝 (G t)) := fun t ↦
    ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.tendsto G).comp hlim
  refine ⟨φ, hφ, IccExtend zero_le_one G, hGlip.IccExtend zero_le_one, ?_, fun x hx ↦ ?_⟩
  · rw [IccExtend_image_Icc]
    refine Subset.antisymm (range_subset_iff.2 fun t ↦ hR.closure_subset <|
      mem_closure_of_tendsto_of_exists_dist_le (hev t) (hε.comp hφ.tendsto_atTop)
        fun m ↦ hclose (φ m) t t.2) fun x hx ↦ ?_
    exact BoundedContinuousFunction.mem_range_of_tendsto_of_exists_dist_le hlim
      (hδ.comp hφ.tendsto_atTop) fun m ↦ let ⟨t, ht, hd⟩ := hcov (φ m) x hx; ⟨⟨t, ht⟩, hd⟩
  · simpa [hF, IccExtend_of_mem _ _ hx] using hev ⟨x, hx⟩
