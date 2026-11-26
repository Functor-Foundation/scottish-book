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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.PSeries

/-!
# The Dvoretzky–Rogers lemma and theorem

`DvoretzkyRogers.exists_vectors`: a finite-dimensional real normed space with `finrank ≥ 2m`
contains `m` vectors of norm greater than `1/2` with `‖∑ aᵢ xᵢ‖ ≤ (∑ aᵢ²)^{1/2}` for all
coefficients.

Identify the space `V` linearly with the Euclidean space `H` of the same dimension and choose an
operator `T : H → V` of norm at most one maximizing `|det|` (a maximal-volume ellipsoid). Given
orthonormal `u₀, …, u_{k-1}` with `2k < dim V`, if every unit vector `z` orthogonal to them had
`‖T z‖ ≤ 1/2`, then stretching by `√2` orthogonally to the `uᵢ` and shrinking by `1/√2` along them
keeps the norm at most one and multiplies the determinant by `2^{(n - 2k)/2} > 1`. So the vectors
`T uᵢ` can be chosen greedily. The proof is split into `exists_max` (a maximal-volume
operator), `exists_stretch` (the stretching map and its determinant, in any finite-dimensional
real inner product space), `norm_inv_sqrt_two_smul_add_le` (the stretched operator stays in the
unit ball) and `exists_unit` (the perturbation step).

`DvoretzkyRogers.exists_summable_not_summable_norm`: every infinite-dimensional real Banach space
contains a series that converges unconditionally but not absolutely (the qualitative form; the
version with prescribed norms `‖xₙ‖ = cₙ` for any square-summable `(cₙ)` is not proved here); with
`summable_norm_iff` this gives `DvoretzkyRogers.finiteDimensional_iff_summable_norm`. Blocks
`y_{k,i}`, `i < (k+1)⁴`, from the lemma, scaled by `(k+1)⁻⁴`: every subset sum of block `k` has
norm at most `(k+1)⁻²` (`norm_sum_inv_smul_le`), while the norms in each block add up to at
least `1/2` (`one_half_le_sum_norm_inv_smul`); two general lemmas about families indexed by a
sigma type with finite fibres (`summable_sigma_of_norm_sum_le`, `not_summable_norm_sigma`) finish
the proof.

The lemma is stated in the form with constant `1/2` and dimension `2m`; we did not compare it with
the formulation of [DR50].

## Auxiliary statements

* `Orthonormal.exists_orthonormalBasis_extension_fin`: an orthonormal family `Fin k → E` extends
  to an orthonormal basis indexed by `Fin (finrank 𝕜 E)` beginning with it.
* `Orthonormal.snoc`: appending an orthogonal unit vector to an orthonormal family `Fin k → E`
  keeps it orthonormal; `DvoretzkyRogers.exists_orthonormal_fin_of_forall_exists`: greedy
  construction of an orthonormal family of vectors with a given property.
* `DvoretzkyRogers.norm_sum_smul_map_le_of_orthonormal`: an operator of norm at most one maps an
  orthonormal family to vectors with `‖∑ aᵢ T uᵢ‖ ≤ (∑ aᵢ²)^{1/2}`.
* `Matrix.toLin_diagonal_apply`: the linear map with diagonal matrix `d` in a basis `b` sends `x`
  to `∑ i, (d i * b.repr x i) • b i`.
* `Orthonormal.inner_right_sum_eq_zero_of_notMem`: `v i` is orthogonal to `∑_{j ∈ s} l j • v j`
  when `i ∉ s`; `OrthonormalBasis.toLin_diagonal_ite_apply`: the diagonal map with entries
  `if p i then α else β` in an orthonormal basis, used in `DvoretzkyRogers.exists_stretch`.

## References

* [DR50] A. Dvoretzky, C. A. Rogers, *Absolute and unconditional convergence in normed linear
  spaces*, Proc. Nat. Acad. Sci. USA 36 (1950), no. 3, 192–197.
-/

@[expose] public section

open Module

namespace DvoretzkyRogers

/-! ### Euclidean ingredients -/

/-- `(a + b) / √2 ≤ √(a² + b²)`, written as `a / √2 + √2 · (b / 2)`. -/
lemma inv_sqrt_two_mul_add_le (a b : ℝ) :
    (√2)⁻¹ * a + √2 * (b / 2) ≤ √(a ^ 2 + b ^ 2) := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (√2)⁻¹ = √2 / 2 := by
    field_simp
    linarith [hs2]
  rw [hinv]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a - b)]

/-- If `T` has norm at most one and halves the norm of `z ⊥ y`, then the operator that shrinks
`y` by `√2` and stretches `z` by `√2` still maps `y + z` into the ball of radius `‖y + z‖`. -/
lemma norm_inv_sqrt_two_smul_add_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} (hT : ‖T‖ ≤ 1) {y z : E}
    (hyz : inner ℝ y z = 0) (hz : ‖T z‖ ≤ ‖z‖ / 2) :
    ‖(√2)⁻¹ • T y + √2 • T z‖ ≤ ‖y + z‖ := by
  have hy : ‖T y‖ ≤ ‖y‖ := by simpa using T.le_of_opNorm_le hT y
  rw [← Real.sqrt_sq (norm_nonneg (y + z)), sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hyz]
  calc ‖(√2)⁻¹ • T y + √2 • T z‖
      ≤ (√2)⁻¹ * ‖y‖ + √2 * (‖z‖ / 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        · exact mul_le_mul_of_nonneg_left hy (by positivity)
        · exact mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ √(‖y‖ ^ 2 + ‖z‖ ^ 2) := inv_sqrt_two_mul_add_le _ _
    _ = √(‖y‖ * ‖y‖ + ‖z‖ * ‖z‖) := by rw [sq, sq]

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Product of the diagonal entries `1/√2` (first `k`) and `√2` (rest) exceeds `1` when `2k < n`. -/
lemma prod_gt_one {n k : ℕ} (hk : 2 * k < n) :
    1 < ∏ i : Fin n, (if i.val < k then (Real.sqrt 2)⁻¹ else Real.sqrt 2) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ if i < k then (Real.sqrt 2)⁻¹ else Real.sqrt 2),
    ← Finset.prod_range_mul_prod_Ico _ (show k ≤ n by omega)]
  have h1 : ∏ i ∈ Finset.range k, (if i < k then (Real.sqrt 2)⁻¹ else Real.sqrt 2) =
      (Real.sqrt 2)⁻¹ ^ k := by
    rw [Finset.prod_congr rfl (fun i hi ↦ if_pos (Finset.mem_range.1 hi)), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ i ∈ Finset.Ico k n, (if i < k then (Real.sqrt 2)⁻¹ else Real.sqrt 2) =
      Real.sqrt 2 ^ (n - k) := by
    rw [Finset.prod_congr rfl (fun i hi ↦ if_neg (not_lt.2 (Finset.mem_Ico.1 hi).1)),
      Finset.prod_const, Nat.card_Ico]
  rw [h1, h2, show n - k = k + (n - 2 * k) by omega, pow_add, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  exact one_lt_pow₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two) (by omega)


/-- An orthonormal family `u : Fin k → F` with `k ≤ finrank 𝕜 F` extends to an orthonormal basis
indexed by `Fin (finrank 𝕜 F)` whose first `k` vectors are the `u j`. -/
theorem _root_.Orthonormal.exists_orthonormalBasis_extension_fin {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] {k : ℕ}
    {u : Fin k → F} (hu : Orthonormal 𝕜 u) (hk : k ≤ finrank 𝕜 F) :
    ∃ b : OrthonormalBasis (Fin (finrank 𝕜 F)) 𝕜 F, ∀ j, b (Fin.castLE hk j) = u j := by
  let v : Fin (finrank 𝕜 F) → F := fun i ↦ if h : i.val < k then u ⟨i.val, h⟩ else 0
  have hv : Orthonormal 𝕜 ({i : Fin (finrank 𝕜 F) | i.val < k}.domRestrict v) := by
    have e : {i : Fin (finrank 𝕜 F) | i.val < k}.domRestrict v =
        u ∘ fun i ↦ (⟨i.1.val, i.2⟩ : Fin k) := by
      funext ⟨i, hi⟩
      simp [v, Set.domRestrict, show i.val < k from hi]
    rw [e]
    exact hu.comp _ fun i j h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, fun j ↦ by simp [hb _ (show (Fin.castLE hk j).val < k from j.2), v]⟩

/-- Appending a unit vector `z` orthogonal to an orthonormal family `u : Fin k → F` gives an
orthonormal family `Fin.snoc u z`. -/
theorem _root_.Orthonormal.snoc {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {k : ℕ} {u : Fin k → F} (hu : Orthonormal 𝕜 u) {z : F}
    (hz : ‖z‖ = 1) (hzu : ∀ j, inner 𝕜 (u j) z = 0) :
    Orthonormal 𝕜 (Fin.snoc u z : Fin (k + 1) → F) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hz
    · simpa using hu.1 j
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using inner_eq_zero_symm.1 (hzu j)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using hzu i
      | cast j => simpa using hu.2 (fun h ↦ hij (by rw [h]))

/-- **Greedy orthonormal families.** If every orthonormal family `u : Fin k → F` with `k < m` is
orthogonal to a unit vector satisfying `P`, then some orthonormal family `u : Fin m → F`
consists of vectors satisfying `P`. -/
theorem exists_orthonormal_fin_of_forall_exists {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {P : F → Prop} (m : ℕ)
    (h : ∀ k < m, ∀ u : Fin k → F, Orthonormal 𝕜 u →
      ∃ z, ‖z‖ = 1 ∧ (∀ j, inner 𝕜 (u j) z = 0) ∧ P z) :
    ∃ u : Fin m → F, Orthonormal 𝕜 u ∧ ∀ i, P (u i) := by
  suffices ∀ k ≤ m, ∃ u : Fin k → F, Orthonormal 𝕜 u ∧ ∀ i, P (u i) from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hu, hPu⟩ := ih (by omega)
    obtain ⟨z, hz1, hzu, hPz⟩ := h k (by omega) u hu
    refine ⟨Fin.snoc u z, hu.snoc hz1 hzu, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · simpa using hPz
    · simpa using hPu j

/-- The linear map with diagonal matrix `d` in a basis `b` sends `x` to
`∑ i, (d i * b.repr x i) • b i`. -/
theorem _root_.Matrix.toLin_diagonal_apply {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M) (d : ι → R) (x : M) :
    Matrix.toLin b b (Matrix.diagonal d) x = ∑ i, (d i * b.repr x i) • b i := by
  simp [Matrix.toLin_apply, Matrix.mulVec_diagonal]

/-- A vector of an orthonormal family is orthogonal to every combination of the vectors with
indices in a finite set not containing its own index. -/
theorem _root_.Orthonormal.inner_right_sum_eq_zero_of_notMem {𝕜 F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {v : ι → F} (hv : Orthonormal 𝕜 v)
    (l : ι → 𝕜) {s : Finset ι} {i : ι} (hi : i ∉ s) : inner 𝕜 (v i) (∑ j ∈ s, l j • v j) = 0 := by
  classical
  simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp hv, hi]

/-- The linear map with diagonal matrix `if p i then α else β` in an orthonormal basis `b` sends
`x` to `α • ∑_{p i} ⟪b i, x⟫ • b i + β • ∑_{¬ p i} ⟪b i, x⟫ • b i`. -/
theorem _root_.OrthonormalBasis.toLin_diagonal_ite_apply {ι 𝕜 F : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 F) (p : ι → Prop) [DecidablePred p] (α β : 𝕜) (x : F) :
    Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal fun i ↦ if p i then α else β) x =
      α • ∑ i ∈ Finset.univ.filter p, inner 𝕜 (b i) x • b i +
        β • ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), inner 𝕜 (b i) x • b i := by
  rw [Matrix.toLin_diagonal_apply, ← Finset.sum_filter_add_sum_filter_not _ p]
  simp only [Finset.smul_sum, smul_smul, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_ <;>
    simp_all only [Finset.mem_filter, if_true, if_false]

/-- **The stretching map.** For orthonormal `u₀, …, u_{k-1}` with `2k < dim E` there is a linear
map of determinant greater than one that shrinks by `√2` along the `uⱼ` and stretches by `√2`
orthogonally to them: every `x` splits as `y + z` with `z ⊥ y`, `z ⊥ uⱼ` and
`A x = y / √2 + √2 z`. -/
lemma exists_stretch {k : ℕ} (hk : 2 * k < finrank ℝ E) {u : Fin k → E} (hu : Orthonormal ℝ u) :
    ∃ A : E →ₗ[ℝ] E, 1 < LinearMap.det A ∧ ∀ x, ∃ y z : E, y + z = x ∧ inner ℝ y z = 0 ∧
      (∀ j, inner ℝ (u j) z = 0) ∧ A x = (√2)⁻¹ • y + √2 • z := by
  obtain ⟨b, hbu⟩ := hu.exists_orthonormalBasis_extension_fin (by omega)
  -- the two components of `x`
  let Y : E → E := fun x ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (finrank ℝ E) ↦ i.val < k), inner ℝ (b i) x • b i
  let Z : E → E := fun x ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin (finrank ℝ E) ↦ ¬ i.val < k), inner ℝ (b i) x • b i
  have hZperp : ∀ x i, i.val < k → inner ℝ (b i) (Z x) = 0 := fun x i hi ↦
    b.orthonormal.inner_right_sum_eq_zero_of_notMem _ fun h ↦ (Finset.mem_filter.1 h).2 hi
  -- the stretching map is diagonal in `b`
  refine ⟨Matrix.toLin b.toBasis b.toBasis
    (Matrix.diagonal fun i ↦ if i.val < k then (√2)⁻¹ else √2), ?_,
    fun x ↦ ⟨Y x, Z x, ?_, ?_, fun j ↦ ?_, ?_⟩⟩
  · rw [LinearMap.det_toLin, Matrix.det_diagonal]
    exact prod_gt_one hk
  · exact (Finset.sum_filter_add_sum_filter_not _ _ _).trans (b.sum_repr' x)
  · simp only [Y, sum_inner, real_inner_smul_left]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hZperp x i (Finset.mem_filter.1 hi).2, mul_zero]
  · rw [← hbu j]
    exact hZperp x _ j.2
  · exact b.toLin_diagonal_ite_apply (fun i ↦ i.val < k) _ _ x

end Euclidean

/-! ### Families indexed by sigma types -/

section Sigma

variable {E : Type*} [NormedAddCommGroup E]

/-- A family indexed by a sigma type with finite fibres is summable if, on every fibre, all
subset sums are bounded in norm by the terms of a summable sequence. -/
lemma summable_sigma_of_norm_sum_le [CompleteSpace E] {κ : Type*} {β : κ → Type*}
    [∀ k, Fintype (β k)] {f : (Σ k, β k) → E} {g : κ → ℝ} (hg : Summable g)
    (h : ∀ k (S : Finset (β k)), ‖∑ i ∈ S, f ⟨k, i⟩‖ ≤ g k) : Summable f := by
  classical
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by simpa using h k ∅
  have hfin : ∀ t : Finset (Σ k, β k), ‖∑ p ∈ t, f p‖ ≤ ∑ k ∈ t.image Sigma.fst, g k := by
    intro t
    have e : ∑ p ∈ t, f p = ∑ k ∈ t.image Sigma.fst,
        ∑ i ∈ t.preimage (Sigma.mk k) sigma_mk_injective.injOn, f ⟨k, i⟩ := by
      conv_lhs => rw [← Finset.sigma_image_fst_preimage_mk t]
      exact Finset.sum_sigma _ _ _
    rw [e]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ h k _)
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hg ε hε
  refine ⟨s₀.sigma fun _ ↦ Finset.univ, fun t ht ↦ ?_⟩
  have hdis : Disjoint (t.image Sigma.fst) s₀ := by
    rw [Finset.disjoint_left]
    intro k hk hks
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.disjoint_left.1 ht hp (Finset.mem_sigma.2 ⟨hks, Finset.mem_univ _⟩)
  have h1 := hs₀ _ hdis
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hg0 k)] at h1
  exact (hfin t).trans_lt h1

/-- A family indexed by a sigma type with infinitely many finite fibres is not absolutely summable
if the norms on every fibre add up to at least a fixed `c > 0`. -/
lemma not_summable_norm_sigma {κ : Type*} [Infinite κ] {β : κ → Type*} [∀ k, Fintype (β k)]
    {f : (Σ k, β k) → E} {c : ℝ} (hc : 0 < c) (h : ∀ k, c ≤ ∑ i, ‖f ⟨k, i⟩‖) :
    ¬ Summable fun p ↦ ‖f p‖ := by
  intro hs
  have h2 := ((summable_sigma_of_nonneg fun p ↦ norm_nonneg (f p)).1 hs).2
  obtain ⟨k, hk⟩ := (h2.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)).exists
  rw [tsum_fintype] at hk
  exact absurd (h k) (not_le.2 hk)

end Sigma

/-! ### The lemma -/

section Lemma

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "H" => EuclideanSpace ℝ (Fin (finrank ℝ V))

/-- A fixed linear identification of `V` with the Euclidean space of the same dimension. -/
noncomputable def ident : V ≃L[ℝ] H :=
  (LinearEquiv.ofFinrankEq V H (by simp)).toContinuousLinearEquiv

/-- The volume functional `|det(L ∘ T)|`. -/
noncomputable def vol (T : H →L[ℝ] V) : ℝ :=
  |((ident (V := V) : V →L[ℝ] H).comp T).det|

lemma continuous_vol : Continuous (vol (V := V)) := by
  unfold vol
  exact continuous_abs.comp (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.compL ℝ H V H (ident (V := V) : V →L[ℝ] H)).continuous))

/-- A maximizer of `vol` on the unit ball of operators (a maximal-volume ellipsoid). -/
lemma exists_max :
    ∃ T : H →L[ℝ] V, ‖T‖ ≤ 1 ∧ 0 < vol T ∧ ∀ T' : H →L[ℝ] V, ‖T'‖ ≤ 1 → vol T' ≤ vol T := by
  have hK : IsCompact (Metric.closedBall (0 : H →L[ℝ] V) 1) := isCompact_closedBall 0 1
  obtain ⟨T, hT, hmax⟩ := hK.exists_isMaxOn ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_vol (V := V)).continuousOn
  set c : ℝ := 1 / (‖(ident (V := V)).symm.toContinuousLinearMap‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  set T₀ : H →L[ℝ] V := c • (ident (V := V)).symm.toContinuousLinearMap with hT₀
  have hT₀n : ‖T₀‖ ≤ 1 := by
    rw [hT₀, norm_smul, Real.norm_of_nonneg hc0.le, hc]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hvol₀ : 0 < vol T₀ := by
    unfold vol
    have : ((ident (V := V) : V →L[ℝ] H).comp T₀) = c • ContinuousLinearMap.id ℝ H := by
      ext x
      simp [hT₀]
    rw [this]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact abs_pos.2 (pow_ne_zero _ hc0.ne')
  refine ⟨T, by simpa using hT, lt_of_lt_of_le hvol₀ (hmax (by simpa using hT₀n)), fun T' hT' ↦ ?_⟩
  exact hmax (by simpa using hT')

/-- The volume of `T ∘ A` is the volume of `T` times `|det A|`. -/
lemma vol_comp (T : H →L[ℝ] V) (A : H →ₗ[ℝ] H) :
    vol (T.comp (LinearMap.toContinuousLinearMap A)) = vol T * |LinearMap.det A| := by
  unfold vol
  rw [← ContinuousLinearMap.comp_assoc]
  simp only [ContinuousLinearMap.det]
  rw [show ((((ident (V := V) : V →L[ℝ] H).comp T).comp (LinearMap.toContinuousLinearMap A) :
      H →L[ℝ] H) : H →ₗ[ℝ] H) =
      (((ident (V := V) : V →L[ℝ] H).comp T : H →L[ℝ] H) : H →ₗ[ℝ] H).comp A from rfl,
    LinearMap.det_comp, abs_mul]

/-- **Perturbation step.** At a maximizer of `vol`, for orthonormal `u₀, …, u_{k-1}` with `2k < n`
there is a unit vector orthogonal to all `uⱼ` with `‖T z‖ > 1/2`. -/
lemma exists_unit {T : H →L[ℝ] V} (hT : ‖T‖ ≤ 1) (hpos : 0 < vol T)
    (hmax : ∀ T' : H →L[ℝ] V, ‖T'‖ ≤ 1 → vol T' ≤ vol T) {k : ℕ} (hk : 2 * k < finrank ℝ V)
    (u : Fin k → H) (hu : Orthonormal ℝ u) :
    ∃ z : H, ‖z‖ = 1 ∧ (∀ j, inner ℝ (u j) z = 0) ∧ 1 / 2 < ‖T z‖ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hTz : ∀ z : H, (∀ j, inner ℝ (u j) z = 0) → ‖T z‖ ≤ ‖z‖ / 2 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h1 := hcon (‖z‖⁻¹ • z) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne'])
      (fun j ↦ by rw [inner_smul_right, hz j, mul_zero])
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
    have := (inv_mul_le_iff₀ hz').1 h1
    linarith
  obtain ⟨A, hA1, hA⟩ := exists_stretch (by simpa using hk) hu
  have hTA : ‖T.comp (LinearMap.toContinuousLinearMap A)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    obtain ⟨y, z, rfl, hyz, hzu, hAx⟩ := hA x
    rw [one_mul, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', hAx,
      map_add, map_smul, map_smul]
    exact norm_inv_sqrt_two_smul_add_le hT hyz (hTz z hzu)
  have := hmax _ hTA
  rw [vol_comp, abs_of_pos (by linarith : (0 : ℝ) < LinearMap.det A)] at this
  nlinarith

lemma norm_sum_smul_of_orthonormal {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {u : Fin k → E} (hu : Orthonormal ℝ u) (a : Fin k → ℝ) :
    ‖∑ i, a i • u i‖ = Real.sqrt (∑ i, a i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  congr 1
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.1 hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- An operator of norm at most one maps an orthonormal family `u` to vectors `T (u i)` with
`‖∑ aᵢ T uᵢ‖ ≤ (∑ aᵢ²)^{1/2}` for all coefficients. -/
lemma norm_sum_smul_map_le_of_orthonormal {k : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hT : ‖T‖ ≤ 1) {u : Fin k → E} (hu : Orthonormal ℝ u) (a : Fin k → ℝ) :
    ‖∑ i, a i • T (u i)‖ ≤ Real.sqrt (∑ i, a i ^ 2) := by
  calc ‖∑ i, a i • T (u i)‖ = ‖T (∑ i, a i • u i)‖ := by simp [map_sum, map_smul]
    _ ≤ ‖∑ i, a i • u i‖ := by simpa using T.le_of_opNorm_le hT (∑ i, a i • u i)
    _ = Real.sqrt (∑ i, a i ^ 2) := norm_sum_smul_of_orthonormal hu a

/-- **Dvoretzky–Rogers lemma** (a form with constant `1/2`). In a finite-dimensional real normed
space with `finrank ≥ 2m` there are `m` vectors of norm greater than `1/2` with
`‖∑ aᵢ xᵢ‖ ≤ (∑ aᵢ²)^{1/2}` for all coefficients. -/
theorem exists_vectors (m : ℕ) (hm : 2 * m ≤ finrank ℝ V) :
    ∃ x : Fin m → V, (∀ i, 1 / 2 < ‖x i‖) ∧
      ∀ a : Fin m → ℝ, ‖∑ i, a i • x i‖ ≤ Real.sqrt (∑ i, a i ^ 2) := by
  obtain ⟨T, hT, hpos, hmax⟩ := exists_max (V := V)
  obtain ⟨u, hu, hTu⟩ := exists_orthonormal_fin_of_forall_exists (𝕜 := ℝ)
    (P := fun z ↦ 1 / 2 < ‖T z‖) m fun k hk u hu ↦ exists_unit hT hpos hmax (by omega) u hu
  exact ⟨fun i ↦ T (u i), hTu, norm_sum_smul_map_le_of_orthonormal hT hu⟩

end Lemma

/-! ### The theorem -/

section Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subset sums of a block `y` as in the Dvoretzky–Rogers lemma, scaled by `1 / N`, have norm at
most `1 / √N`. -/
lemma norm_sum_inv_smul_le {N : ℕ} {y : Fin N → E}
    (hy : ∀ a : Fin N → ℝ, ‖∑ i, a i • y i‖ ≤ √(∑ i, a i ^ 2)) (S : Finset (Fin N)) :
    ‖∑ i ∈ S, (N : ℝ)⁻¹ • y i‖ ≤ (√N)⁻¹ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [Finset.eq_empty_of_isEmpty S]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ∑ i ∈ S, (N : ℝ)⁻¹ • y i =
      (N : ℝ)⁻¹ • ∑ i, (if i ∈ S then (1 : ℝ) else 0) • y i := by
    simp [Finset.smul_sum, ite_smul, Finset.sum_ite_mem]
  have e2 : ∑ i, (if i ∈ S then (1 : ℝ) else 0) ^ 2 = S.card := by
    simp [ite_pow, Finset.sum_ite_mem]
  have hcS : (S.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * ‖∑ i, (if i ∈ S then (1 : ℝ) else 0) • y i‖
      ≤ (N : ℝ)⁻¹ * √N := by
        refine mul_le_mul_of_nonneg_left ((hy _).trans ?_) (by positivity)
        rw [e2]
        exact Real.sqrt_le_sqrt hcS
    _ = (√N)⁻¹ := by
        rw [inv_mul_eq_div, Real.sqrt_div_self]

/-- The norms of a block of vectors of norm greater than `1/2`, scaled by `1 / N`, add up to at
least `1/2`. -/
lemma one_half_le_sum_norm_inv_smul {N : ℕ} (hN : 0 < N) {y : Fin N → E}
    (hy : ∀ i, 1 / 2 < ‖y i‖) : 1 / 2 ≤ ∑ i, ‖(N : ℝ)⁻¹ • y i‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (1 : ℝ) / 2 = ∑ _i : Fin N, (N : ℝ)⁻¹ * (1 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hN'.ne', one_mul]
    _ ≤ ∑ i, ‖(N : ℝ)⁻¹ • y i‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hy i).le (by positivity)

end Blocks

/-- An infinite-dimensional space has finite-dimensional subspaces of every dimension. -/
lemma exists_submodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) (N : ℕ) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ finrank ℝ W = N := by
  have hr : (N : Cardinal) ≤ Module.rank ℝ E := by
    have : ¬ Module.rank ℝ E < Cardinal.aleph0 := fun h ↦ hE (rank_lt_aleph0_iff.1 h)
    exact (Cardinal.natCast_lt_aleph0 (n := N)).le.trans (not_lt.1 this)
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hr
  refine ⟨Submodule.span ℝ (s : Set E), inferInstance, ?_⟩
  rw [finrank_span_finset_eq_card hli, hs]

/-- In an infinite-dimensional real normed space there are, for every `N`, `N` vectors of norm
greater than `1/2` with `‖∑ aᵢ xᵢ‖ ≤ (∑ aᵢ²)^{1/2}` for all coefficients. -/
lemma exists_vectors_of_not_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E) (N : ℕ) :
    ∃ y : Fin N → E, (∀ i, 1 / 2 < ‖y i‖) ∧
      ∀ a : Fin N → ℝ, ‖∑ i, a i • y i‖ ≤ Real.sqrt (∑ i, a i ^ 2) := by
  obtain ⟨W, hW, hWr⟩ := exists_submodule E hE (2 * N)
  obtain ⟨y, hy1, hy2⟩ := exists_vectors (V := W) N hWr.ge
  refine ⟨fun i ↦ (y i : E), fun i ↦ by simpa using hy1 i, fun a ↦ ?_⟩
  have e : ∑ i, a i • (y i : E) = ((∑ i, a i • y i : W) : E) := by simp
  rw [e]
  simpa using hy2 a

/-- **Dvoretzky–Rogers theorem** (qualitative form). Every infinite-dimensional real Banach space
contains an unconditionally convergent (`Summable`) series that does not converge absolutely. -/
theorem exists_summable_not_summable_norm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℝ E) : ∃ x : ℕ → E, Summable x ∧ ¬ Summable fun n ↦ ‖x n‖ := by
  let m : ℕ → ℕ := fun k ↦ (k + 1) ^ 4
  choose y hy1 hy2 using fun k ↦ exists_vectors_of_not_finiteDimensional hE (m k)
  let f : (Σ k, Fin (m k)) → E := fun p ↦ ((m p.1 : ℕ) : ℝ)⁻¹ • y p.1 p.2
  have hsq : ∀ k, (√(m k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [one_div, show ((m k : ℕ) : ℝ) = (((k : ℝ) + 1) ^ 2) ^ 2 by simp [m]; ring,
      Real.sqrt_sq (by positivity)]
  have hfs : Summable f := by
    refine summable_sigma_of_norm_sum_le (g := fun k ↦ (√(m k : ℝ))⁻¹) ?_
      fun k S ↦ norm_sum_inv_smul_le (hy2 k) S
    simp_rw [hsq]
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hfn : ¬ Summable fun p ↦ ‖f p‖ :=
    not_summable_norm_sigma (c := 1 / 2) (by norm_num)
      fun k ↦ one_half_le_sum_norm_inv_smul (by positivity) (hy1 k)
  have : Infinite (Σ k, Fin (m k)) :=
    Infinite.of_injective (fun k : ℕ ↦ (⟨k, ⟨0, by positivity⟩⟩ : Σ k, Fin (m k)))
      fun a b h ↦ (Sigma.mk.inj_iff.1 h).1
  let _ : Denumerable (Σ k, Fin (m k)) := Denumerable.ofEncodableOfInfinite _
  let e := Denumerable.eqv (Σ k, Fin (m k))
  refine ⟨f ∘ e.symm, (e.symm.summable_iff).2 hfs, fun h ↦ hfn ?_⟩
  exact (e.symm.summable_iff (f := fun p ↦ ‖f p‖)).1 h

/-- A real Banach space is finite-dimensional if and only if every unconditionally convergent
series in it converges absolutely (`summable_norm_iff` in one direction, the Dvoretzky–Rogers
theorem in the other). -/
theorem finiteDimensional_iff_summable_norm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    FiniteDimensional ℝ E ↔ ∀ x : ℕ → E, Summable x → Summable fun n ↦ ‖x n‖ := by
  refine ⟨fun _ x hx ↦ summable_norm_iff.2 hx, fun h ↦ ?_⟩
  by_contra hE
  obtain ⟨x, hx, hxn⟩ := exists_summable_not_summable_norm E hE
  exact hxn (h x hx)

end DvoretzkyRogers

end
