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

public import FormalConjecturesForMathlib.Topology.Algebra.StrongIso
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Moving isometry groups into one Hilbert space

If `J : K →ₗᵢ H` is a linear isometry between real Hilbert spaces, then `T ↦ J T J* + (1 - J J*)`
is a homomorphism `StrongIso ℝ K →* StrongIso ℝ H` which is a topological embedding for the strong
topologies (`T y = J* (Φ(T) (J y))`). Every separable real Hilbert space embeds isometrically into
`ℓ²(ℕ, ℝ)` (a Hilbert basis has countable index), and `ℓ²(ℕ, ℝ)` is separable, so
`StrongIso ℝ ℓ²(ℕ, ℝ)` is a second countable topological group containing a copy of
`StrongIso ℝ K` for every separable real Hilbert space `K`.

## Main declarations

* `IsometryTransfer.transfer J`: the homomorphism `T ↦ J T J* + (1 - J J*)`;
  `IsometryTransfer.isInducing_transfer`.
* `IsometryTransfer.Ell2`: the real sequence space `ℓ²(ℕ, ℝ)`, with
  `IsometryTransfer.separableSpace_ell2` and `IsometryTransfer.exists_linearIsometry_ell2`.
* `IsometryTransfer.countable_of_orthonormal`: an orthonormal family in a separable space is
  countable.
-/

open Topology Filter Metric ContinuousLinearMap
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace IsometryTransfer

section Transfer

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (J : K →ₗᵢ[ℝ] H)

/-- The adjoint of `J`. -/
def adj : H →L[ℝ] K := adjoint J.toContinuousLinearMap

lemma adj_apply_map (y : K) : adj J (J y) = y := by
  have h : adj J ∘L J.toContinuousLinearMap = 1 :=
    (J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self).1 fun x ↦ J.norm_map x
  exact congrArg (fun A : K →L[ℝ] K ↦ A y) h

lemma inner_map_sub (z : K) (x : H) : ⟪J z, x - J (adj J x)⟫_ℝ = 0 := by
  have h1 : ⟪J z, x⟫_ℝ = ⟪z, adj J x⟫_ℝ :=
    (adjoint_inner_right J.toContinuousLinearMap z x).symm
  rw [inner_sub_right, h1, J.inner_map_map, sub_self]

/-- `Φ(f) x = J (f (J* x)) + (x - J J* x)`. -/
def phiFun (f : K → K) (x : H) : H := J (f (adj J x)) + (x - J (adj J x))

lemma adj_phiFun (f : K → K) (x : H) : adj J (phiFun J f x) = f (adj J x) := by
  simp [phiFun, map_add, map_sub, adj_apply_map]

lemma phiFun_comp (f g : K → K) (x : H) :
    phiFun J f (phiFun J g x) = phiFun J (f ∘ g) x := by
  rw [phiFun, adj_phiFun]
  simp only [phiFun, Function.comp_apply]
  abel

lemma phiFun_id (x : H) : phiFun J id x = x := by
  simp [phiFun]

lemma norm_phiFun (T : K ≃ₗᵢ[ℝ] K) (x : H) : ‖phiFun J T x‖ = ‖x‖ := by
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real (inner_map_sub J (T (adj J x)) x)
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real (inner_map_sub J (adj J x) x)
  rw [add_sub_cancel] at h2
  have h3 : ‖phiFun J T x‖ * ‖phiFun J T x‖ = ‖x‖ * ‖x‖ := by
    rw [phiFun, h1, h2, J.norm_map, J.norm_map, T.norm_map]
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h3

/-- `Φ(T)` as a linear isometric equivalence of `H`. -/
def phi (T : K ≃ₗᵢ[ℝ] K) : H ≃ₗᵢ[ℝ] H where
  toFun := phiFun J T
  invFun := phiFun J T.symm
  map_add' x y := by
    simp only [phiFun, map_add]
    abel
  map_smul' c x := by
    simp only [phiFun, map_smul, RingHom.id_apply, smul_add, smul_sub]
  left_inv x := by
    rw [phiFun_comp]
    have : (⇑T.symm ∘ ⇑T) = id := funext fun y ↦ T.symm_apply_apply y
    rw [this, phiFun_id]
  right_inv x := by
    rw [phiFun_comp]
    have : (⇑T ∘ ⇑T.symm) = id := funext fun y ↦ T.apply_symm_apply y
    rw [this, phiFun_id]
  norm_map' x := norm_phiFun J T x

lemma phi_apply (T : K ≃ₗᵢ[ℝ] K) (x : H) : phi J T x = phiFun J T x := rfl

/-- The transfer homomorphism `StrongIso ℝ K →* StrongIso ℝ H`. -/
def transfer : StrongIso ℝ K →* StrongIso ℝ H where
  toFun U := StrongIso.toIso.symm (phi J (StrongIso.toIso U))
  map_one' := by
    apply StrongIso.toIso.injective
    ext1 x
    change phiFun J (StrongIso.toIso (1 : StrongIso ℝ K)) x = x
    exact phiFun_id J x
  map_mul' U V := by
    apply StrongIso.toIso.injective
    ext1 x
    change phiFun J (StrongIso.toIso (U * V)) x =
      phiFun J (StrongIso.toIso U) (phiFun J (StrongIso.toIso V) x)
    rw [phiFun_comp]
    rfl

lemma toIso_transfer_apply (U : StrongIso ℝ K) (x : H) :
    StrongIso.toIso (transfer J U) x = phiFun J (StrongIso.toIso U) x := rfl

lemma continuous_transfer : Continuous (transfer J) := by
  refine StrongIso.isInducing_toFun.continuous_iff.2 (continuous_pi fun x ↦ ?_)
  change Continuous fun U : StrongIso ℝ K ↦ phiFun J (StrongIso.toIso U) x
  simp only [phiFun]
  exact (J.continuous.comp (StrongIso.continuous_apply (adj J x))).add continuous_const

lemma isInducing_transfer : IsInducing (transfer J) := by
  set g : StrongIso ℝ H → K → K := fun V y ↦ adj J (StrongIso.toIso V (J y))
  have hg : Continuous g :=
    continuous_pi fun y ↦ (adj J).continuous.comp (StrongIso.continuous_apply (J y))
  refine IsInducing.of_comp (continuous_transfer J) hg ?_
  have : g ∘ transfer J = StrongIso.toFun := by
    funext U y
    simp only [g, Function.comp_apply, toIso_transfer_apply, adj_phiFun, adj_apply_map]
    rfl
  rw [this]
  exact StrongIso.isInducing_toFun

end Transfer

section Separable

/-- The real sequence space `ℓ²(ℕ, ℝ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Distinct vectors of an orthonormal family are at distance `√2 > 1`. -/
lemma one_lt_dist_of_orthonormal {ι : Type*} {v : ι → K} (hv : Orthonormal ℝ v) {i j : ι}
    (hij : i ≠ j) : 1 < dist (v i) (v j) := by
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- An orthonormal family in a separable space has countable index. -/
lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace K] {ι : Type*} {v : ι → K}
    (hv : Orthonormal ℝ v) : Countable ι := by
  have hd : (Set.univ : Set ι).PairwiseDisjoint fun i ↦ ball (v i) (1 / 2) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    have h1 := one_lt_dist_of_orthonormal hv hij
    have := dist_triangle_right (v i) (v j) x
    rw [mem_ball] at hx1 hx2
    rw [dist_comm] at hx1 hx2
    linarith
  have := hd.countable_of_isOpen (fun i _ ↦ isOpen_ball) fun i _ ↦
    ⟨v i, mem_ball_self (by norm_num)⟩
  exact Set.countable_univ_iff.1 this

instance separableSpace_ell2 : TopologicalSpace.SeparableSpace Ell2 := by
  set b : HilbertBasis ℕ ℝ Ell2 := default
  have h1 : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
  have h2 := h1.span (R := ℝ)
  have h3 := h2.closure
  have h4 : closure (Submodule.span ℝ (Set.range b) : Set Ell2) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe]
  rw [h4] at h3
  exact TopologicalSpace.isSeparable_univ_iff.1 h3

/-- Every separable real Hilbert space embeds isometrically into `ℓ²(ℕ, ℝ)`. -/
lemma exists_linearIsometry_ell2 [CompleteSpace K] [TopologicalSpace.SeparableSpace K] :
    Nonempty (K →ₗᵢ[ℝ] Ell2) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ K
  have := countable_of_orthonormal b.orthonormal
  obtain ⟨e, he⟩ := Countable.exists_injective_nat w
  set c : HilbertBasis ℕ ℝ Ell2 := default
  have hv : Orthonormal ℝ (c ∘ e) := c.orthonormal.comp e he
  exact ⟨hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry⟩

end Separable

end IsometryTransfer
