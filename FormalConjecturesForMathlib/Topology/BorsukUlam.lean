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

public import FormalConjecturesForMathlib.Combinatorics.Tucker.Lemma
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Borsuk–Ulam theorem

## Main statements

* `BorsukUlam.exists_zero_of_odd_on_boundary`: a map from the cube `[-1, 1]ⁿ` to `ℝⁿ`, continuous
  on the cube and odd on its boundary, has a zero.
* `BorsukUlam.exists_eq_neg_of_sphere`: for a map `f` from the Euclidean unit sphere `Sⁿ` in
  `ℝⁿ⁺¹` to `ℝⁿ`, continuous on the sphere, some `x` has `f x = f (-x)`.
* `BorsukUlam.exists_eq_neg_of_finrank_lt`: the same for the unit sphere of any finite-dimensional
  real inner product space `V` and any finite-dimensional real normed space `W` of smaller
  dimension; `BorsukUlam.exists_eq_zero_of_odd` (an odd map has a zero) and
  `BorsukUlam.not_mapsTo_sphere_of_odd` (no odd map from the sphere of `V` to the sphere of `W`).

## Proofs

`exists_zero_of_odd_on_boundary`: a continuous map `g` from the cube `[-1, 1]ⁿ` to `ℝⁿ` that is odd
on the boundary has a zero. Otherwise `‖g‖ ≥ ε > 0` on the cube; label the grid point `k` of
`{-m, …, m}ⁿ` by the index `i` of the first coordinate of `v = g(k / m)` of largest absolute value
and by the sign of `vᵢ` (`signLabel`). This labelling is antipodal on the boundary
(`signLabel_neg`), so Tucker's lemma gives two points of a Kuhn simplex (at sup distance at most
`1 / m`, `dist_scale_le`) with labels `(i, b)` and `(i, !b)`; the `i`-th coordinates of their
images differ by at least `2ε` (`two_mul_le_dist_of_signLabel_eq_flipL`), contradicting uniform
continuity. The bound `ε` comes from `IsCompact.exists_pos_forall_le_norm` and the Tucker step is
`exists_dist_le_two_mul_le_dist_of_odd_on_boundary`.

`exists_eq_neg_of_sphere` follows from the cube version applied to `x ↦ f (s x) - f (-s x)`, where
`s x` is the radial projection of `(1 - ‖x‖∞, x)` to the unit sphere; `s` maps the cube onto the
closed upper hemisphere and sends antipodal boundary points to antipodal points of the equator.
This map is continuous (`continuous_sub_comp_toSphere`) and odd on the boundary of the cube
(`sub_comp_toSphere_neg_of_mem_Icc`, through `toSphere_neg`).
The general form transports the sphere of `V` to the Euclidean sphere by a linear isometry and
embeds `W` into `ℝⁿ` by an injective linear map.

## References

* K. Borsuk, *Drei Sätze über die `n`-dimensionale euklidische Sphäre*, Fund. Math. 20 (1933),
  177–190.
* A. W. Tucker, *Some topological properties of disk and sphere*, Proc. First Canadian Math.
  Congress, Montreal 1945, 285–309 (1946).
* J. Matoušek, *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003.
-/

@[expose] public section

namespace BorsukUlam

open Tucker

open Finset

variable {n : ℕ}

/-- Indices of the coordinates of largest absolute value. -/
noncomputable def maxCoords (v : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i ↦ |v i| = ‖v‖

lemma maxCoords_nonempty [NeZero n] (v : Fin n → ℝ) : (maxCoords v).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n)) univ_nonempty
    fun b ↦ ‖v b‖₊
  refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rw [Pi.norm_def, hi, coe_nnnorm, Real.norm_eq_abs]

lemma maxCoords_neg (v : Fin n → ℝ) : maxCoords (-v) = maxCoords v := by
  ext i
  simp [maxCoords]

/-- The first coordinate of largest absolute value. -/
noncomputable def maxIdx [NeZero n] (v : Fin n → ℝ) : Fin n :=
  (maxCoords v).min' (maxCoords_nonempty v)

lemma maxIdx_neg [NeZero n] (v : Fin n → ℝ) : maxIdx (-v) = maxIdx v := by
  unfold maxIdx
  congr 1
  exact maxCoords_neg v

lemma abs_maxIdx [NeZero n] (v : Fin n → ℝ) : |v (maxIdx v)| = ‖v‖ :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (maxCoords_nonempty v))).2

/-- The grid point `k` scaled into the cube. -/
noncomputable def scale (m : ℕ) (k : Fin n → ℤ) : Fin n → ℝ := fun j ↦ (k j : ℝ) / m

lemma scale_mem_cube {m : ℕ} (hm : 1 ≤ m) {k : Fin n → ℤ} (hk : k ∈ grid m) :
    scale m k ∈ Set.Icc (-1 : Fin n → ℝ) 1 := by
  rw [mem_grid] at hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor <;> intro j <;> simp only [scale, Pi.neg_apply, Pi.one_apply]
  · rw [le_div_iff₀ hm']
    have : (-(m : ℤ) : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (hk j).1
    push_cast at this
    linarith
  · rw [div_le_iff₀ hm']
    have : (k j : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast (hk j).2
    push_cast at this
    linarith

lemma scale_neg (m : ℕ) (k : Fin n → ℤ) : scale m (-k) = -scale m k := by
  funext j
  simp [scale, neg_div]

lemma abs_scale_eq_one {m : ℕ} (hm : 1 ≤ m) {k : Fin n → ℤ} {i : Fin n}
    (hi : k i = m ∨ k i = -(m : ℤ)) : |scale m k i| = 1 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rcases hi with hi | hi <;> simp [scale, hi, hm']

/-- Points of `ℤⁿ` at sup distance at most one are scaled to points at sup distance at most
`1 / m`. -/
lemma dist_scale_le {m : ℕ} (hm : 0 < m) {x y : Fin n → ℤ} (hxy : ∀ j, x j ≤ y j + 1)
    (hyx : ∀ j, y j ≤ x j + 1) : dist (scale m x) (scale m y) ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
  have habs : |(x j : ℝ) - y j| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : (y j : ℝ) ≤ x j + 1 := by exact_mod_cast hyx j
      linarith
    · have : (x j : ℝ) ≤ y j + 1 := by exact_mod_cast hxy j
      linarith
  rw [Real.dist_eq, scale, scale, ← sub_div, abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right habs hm'.le

/-- The Tucker label of a vector: the first coordinate of largest absolute value, with its
sign. -/
noncomputable def signLabel [NeZero n] (v : Fin n → ℝ) : Fin n × Bool :=
  (maxIdx v, decide (0 < v (maxIdx v)))

lemma apply_maxIdx_ne_zero [NeZero n] {v : Fin n → ℝ} (hv : v ≠ 0) : v (maxIdx v) ≠ 0 := by
  intro h0
  have h := abs_maxIdx v
  rw [h0, abs_zero, eq_comm, norm_eq_zero] at h
  exact hv h

/-- The Tucker label is antipodal on nonzero vectors. -/
lemma signLabel_neg [NeZero n] {v : Fin n → ℝ} (hv : v ≠ 0) :
    signLabel (-v) = flipL (signLabel v) := by
  have h := apply_maxIdx_ne_zero hv
  simp only [signLabel, flipL, maxIdx_neg, Pi.neg_apply, Prod.mk.injEq, true_and]
  rcases lt_or_gt_of_ne h with h1 | h1
  · simp [show 0 < -v (maxIdx v) by linarith, show ¬ 0 < v (maxIdx v) by linarith]
  · simp [h1, show ¬ 0 < -v (maxIdx v) by linarith]

/-- Two vectors of sup norm at least `ε` with opposite Tucker labels are at sup distance at least
`2 * ε`. -/
lemma two_mul_le_dist_of_signLabel_eq_flipL [NeZero n] {ε : ℝ} {v w : Fin n → ℝ} (hv : ε ≤ ‖v‖)
    (hw : ε ≤ ‖w‖) (h : signLabel w = flipL (signLabel v)) : 2 * ε ≤ dist v w := by
  simp only [signLabel, flipL, Prod.mk.injEq] at h
  obtain ⟨hidx, hsgn⟩ := h
  rw [← abs_maxIdx v] at hv
  rw [← abs_maxIdx w, hidx] at hw
  rw [hidx] at hsgn
  refine le_trans ?_ (dist_le_pi_dist v w (maxIdx v))
  rw [Real.dist_eq]
  by_cases ha : 0 < v (maxIdx v)
  · have hb : w (maxIdx v) ≤ 0 := not_lt.1 fun hb ↦ by simp [ha, hb] at hsgn
    rw [abs_of_pos ha] at hv
    rw [abs_of_nonpos hb] at hw
    rw [abs_of_pos (by linarith)]
    linarith
  · have hb : 0 < w (maxIdx v) := by
      by_contra hb
      simp [ha, hb] at hsgn
    rw [abs_of_nonpos (not_lt.1 ha)] at hv
    rw [abs_of_pos hb] at hw
    rw [abs_of_neg (by linarith)]
    linarith

/-- A map into a normed group, continuous and nowhere zero on a compact set `K`, has norm at least
some `ε > 0` on `K`. -/
theorem _root_.IsCompact.exists_pos_forall_le_norm {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {K : Set X} (hK : IsCompact K) {g : X → E} (hg : ContinuousOn g K)
    (hg0 : ∀ x ∈ K, g x ≠ 0) : ∃ ε > 0, ∀ x ∈ K, ε ≤ ‖g x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hg.norm
  exact ⟨_, norm_pos_iff.2 (hg0 x₀ hx₀), fun x hx ↦ hmin hx⟩

/-- **Tucker step.** If `g` is odd on the boundary of the cube `[-1, 1]ⁿ` and `ε ≤ ‖g x‖` on the
cube for some `ε > 0`, then for every `m ≥ 1` the cube contains points `x`, `y` at sup distance at
most `1 / m` whose images are at sup distance at least `2 * ε`. -/
theorem exists_dist_le_two_mul_le_dist_of_odd_on_boundary [NeZero n]
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hodd : ∀ x ∈ Set.Icc (-1 : Fin n → ℝ) 1, (∃ i, |x i| = 1) → g (-x) = -g x) {ε : ℝ}
    (hε : 0 < ε) (hεg : ∀ x ∈ Set.Icc (-1 : Fin n → ℝ) 1, ε ≤ ‖g x‖) {m : ℕ} (hm : 1 ≤ m) :
    ∃ x ∈ Set.Icc (-1 : Fin n → ℝ) 1, ∃ y ∈ Set.Icc (-1 : Fin n → ℝ) 1,
      dist x y ≤ 1 / m ∧ 2 * ε ≤ dist (g x) (g y) := by
  -- Tucker's lemma for the labelling `k ↦ signLabel (g (k / m))`
  obtain ⟨σ, hσg, hσs, x, hx, y, hy, hxy⟩ :=
    tucker (m := m) (fun k ↦ signLabel (g (scale m k))) fun k hk ⟨i, hi⟩ ↦ by
      rw [scale_neg, hodd _ (scale_mem_cube hm hk) ⟨i, abs_scale_eq_one hm hi⟩]
      exact signLabel_neg (norm_pos_iff.1 (hε.trans_le (hεg _ (scale_mem_cube hm hk))))
  have hmx := scale_mem_cube hm (hσg hx)
  have hmy := scale_mem_cube hm (hσg hy)
  exact ⟨_, hmx, _, hmy, dist_scale_le hm (hσs.spread x hx y hy) (hσs.spread y hy x hx),
    two_mul_le_dist_of_signLabel_eq_flipL (hεg _ hmx) (hεg _ hmy) hxy⟩

/-- **Borsuk–Ulam theorem, cube form.** A map from the cube `[-1, 1]ⁿ` to `ℝⁿ`, continuous on the
cube and odd on its boundary, has a zero in the cube. -/
theorem exists_zero_of_odd_on_boundary (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : ContinuousOn g (Set.Icc (-1) 1))
    (hodd : ∀ x ∈ Set.Icc (-1 : Fin n → ℝ) 1, (∃ i, |x i| = 1) → g (-x) = -g x) :
    ∃ x ∈ Set.Icc (-1 : Fin n → ℝ) 1, g x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, Subsingleton.elim _ _⟩
  have : NeZero n := ⟨hn.ne'⟩
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hK : IsCompact (Set.Icc (-1 : Fin n → ℝ) 1) := isCompact_Icc
  obtain ⟨ε, hε, hεg⟩ := hK.exists_pos_forall_le_norm hg hcon
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) _ hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
  -- two points `1 / (k₀ + 1)`-close with images `2 ε`-far, against uniform continuity
  obtain ⟨x, hx, y, hy, hxy, hfar⟩ :=
    exists_dist_le_two_mul_le_dist_of_odd_on_boundary hodd hε hεg (Nat.le_add_left 1 k₀)
  have hclose := hunif _ hx _ hy (hxy.trans_lt (by push_cast; exact hk₀))
  linarith

/-- The point `(1 - ‖x‖∞, x)` of `ℝⁿ⁺¹` over a point `x` of the cube. -/
noncomputable def lift {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.cons (1 - ‖x‖) x)

lemma lift_ne_zero {n : ℕ} (x : Fin n → ℝ) : lift x ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) h
  have hs : ∀ j : Fin n, x j = 0 := fun j ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v j.succ) h
    simpa [lift] using this
  have hx : x = 0 := funext hs
  simp [lift, hx] at h0

lemma continuous_lift {n : ℕ} : Continuous (lift (n := n)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
    ((continuous_const.sub continuous_norm).finCons continuous_id)

lemma lift_neg {n : ℕ} {x : Fin n → ℝ} (hx : ‖x‖ = 1) : lift (-x) = -lift x := by
  have hc : (Fin.cons (1 - ‖-x‖) (-x) : Fin (n + 1) → ℝ) = -Fin.cons (1 - ‖x‖) x := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [hx]
    · simp
  simp only [lift, hc, map_neg]

/-- The radial projection of `lift x` to the unit sphere; for `x` in the cube `[-1, 1]ⁿ` it lies
in the closed upper hemisphere. -/
noncomputable def toSphere {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖lift x‖⁻¹ • lift x

lemma toSphere_mem {n : ℕ} (x : Fin n → ℝ) :
    toSphere x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, toSphere, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (lift_ne_zero x))]

lemma continuous_toSphere {n : ℕ} : Continuous (toSphere (n := n)) :=
  ((continuous_norm.comp continuous_lift).inv₀ fun x ↦ norm_ne_zero_iff.2 (lift_ne_zero x)).smul
    continuous_lift

/-- `toSphere` sends antipodal points of the boundary of the unit ball for the sup norm to
antipodal points. -/
theorem toSphere_neg {n : ℕ} {x : Fin n → ℝ} (hx : ‖x‖ = 1) : toSphere (-x) = -toSphere x := by
  simp only [toSphere, lift_neg hx, norm_neg, smul_neg]

/-- For `f` continuous on the unit sphere of `ℝⁿ⁺¹`, the map `x ↦ f (toSphere x) - f (-toSphere x)`
on `ℝⁿ` is continuous. -/
theorem continuous_sub_comp_toSphere {n : ℕ} {E : Type*} [TopologicalSpace E] [Sub E]
    [ContinuousSub E] {f : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    Continuous fun x : Fin n → ℝ ↦ f (toSphere x) - f (-toSphere x) :=
  (hf.comp_continuous continuous_toSphere toSphere_mem).sub
    (hf.comp_continuous continuous_toSphere.neg fun x ↦ by
      rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]
      exact toSphere_mem x)

/-- The map `x ↦ f (toSphere x) - f (-toSphere x)` is odd at every point of the cube `[-1, 1]ⁿ`
with a coordinate `±1`. -/
theorem sub_comp_toSphere_neg_of_mem_Icc {n : ℕ} {E : Type*} [AddGroup E]
    (f : EuclideanSpace ℝ (Fin (n + 1)) → E) {x : Fin n → ℝ} (hx : x ∈ Set.Icc (-1) 1) {i : Fin n}
    (hi : |x i| = 1) :
    f (toSphere (-x)) - f (-toSphere (-x)) = -(f (toSphere x) - f (-toSphere x)) := by
  have hnorm : ‖x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨hx.1 j, hx.2 j⟩
    · simpa [Real.norm_eq_abs, hi] using norm_le_pi_norm x i
  simp only [toSphere_neg hnorm, neg_neg, neg_sub]

/-- **Borsuk–Ulam theorem.** For every map `f` from `ℝⁿ⁺¹` to `ℝⁿ`, continuous on the unit sphere,
some point `x` of the sphere has `f x = f (-x)`. -/
theorem exists_eq_neg_of_sphere {n : ℕ} (f : EuclideanSpace ℝ (Fin (n + 1)) → (Fin n → ℝ))
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    ∃ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x = f (-x) := by
  obtain ⟨x, -, hx⟩ := exists_zero_of_odd_on_boundary _
    (continuous_sub_comp_toSphere hf).continuousOn fun x hx ⟨i, hi⟩ ↦
      sub_comp_toSphere_neg_of_mem_Icc f hx hi
  exact ⟨toSphere x, toSphere_mem x, sub_eq_zero.1 hx⟩

section General

open Metric Module

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Borsuk–Ulam theorem.** If `finrank ℝ W < finrank ℝ V`, every map `f : V → W` continuous on the
unit sphere of the real inner product space `V` takes the same value at some pair of antipodal
points of the sphere. -/
theorem exists_eq_neg_of_finrank_lt (hVW : finrank ℝ W < finrank ℝ V) (f : V → W)
    (hf : ContinuousOn f (sphere 0 1)) : ∃ x ∈ sphere (0 : V) 1, f x = f (-x) := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ V = n + 1 := ⟨finrank ℝ V - 1, by omega⟩
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hn)).repr
  obtain ⟨L, hL⟩ : ∃ L : W →ₗ[ℝ] (Fin n → ℝ), Function.Injective L :=
    Free.exists_linearMap_injective_of_linearIndependent_of_lift_rank_le
      (Pi.basisFun ℝ (Fin n)).linearIndependent
      (by
        rw [← finrank_eq_rank, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast]
        exact_mod_cast (by omega : finrank ℝ W ≤ n))
  have hmaps : Set.MapsTo e.symm (sphere 0 1) (sphere 0 1) := fun y hy ↦ by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 hy
  obtain ⟨y, hy, hxy⟩ := exists_eq_neg_of_sphere (fun y ↦ L (f (e.symm y)))
    (L.continuous_of_finiteDimensional.comp_continuousOn
      (hf.comp e.symm.continuous.continuousOn hmaps))
  refine ⟨e.symm y, hmaps hy, hL ?_⟩
  simpa only [map_neg] using hxy

/-- **Borsuk–Ulam theorem, odd form.** If `finrank ℝ W < finrank ℝ V`, a map `f : V → W` that is
continuous and odd on the unit sphere of `V` vanishes somewhere on the sphere. -/
theorem exists_eq_zero_of_odd (hVW : finrank ℝ W < finrank ℝ V) (f : V → W)
    (hf : ContinuousOn f (sphere 0 1)) (hodd : ∀ x ∈ sphere (0 : V) 1, f (-x) = -f x) :
    ∃ x ∈ sphere (0 : V) 1, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := exists_eq_neg_of_finrank_lt hVW f hf
  refine ⟨x, hx, ?_⟩
  rw [hodd x hx] at hfx
  have h2 : (2 : ℝ) • f x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hfx]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Borsuk–Ulam theorem, sphere form.** If `finrank ℝ W < finrank ℝ V`, no map continuous and
odd on the unit sphere of `V` sends it into the unit sphere of `W`. -/
theorem not_mapsTo_sphere_of_odd (hVW : finrank ℝ W < finrank ℝ V) (f : V → W)
    (hf : ContinuousOn f (sphere 0 1)) (hodd : ∀ x ∈ sphere (0 : V) 1, f (-x) = -f x) :
    ¬ Set.MapsTo f (sphere 0 1) (sphere 0 1) := by
  intro hmaps
  obtain ⟨x, hx, hfx⟩ := exists_eq_zero_of_odd hVW f hf hodd
  have := mem_sphere_zero_iff_norm.1 (hmaps hx)
  rw [hfx, norm_zero] at this
  exact zero_ne_one this

end General

end BorsukUlam
