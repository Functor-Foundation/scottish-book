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
import FormalConjectures.ScottishBook.«10_1»
import FormalConjecturesForMathlib.Analysis.Convex.BoundingBox
import FormalConjecturesForMathlib.Geometry.BoxPacking.Cubes

/-!
# Scottish Book entry 10.1: a sack for the potatoes

We prove the theorem of entry 10.1 (the "sack of potatoes" theorem, first proved in print by
Kosiński, 1957) as recorded in `FormalConjectures/ScottishBook/10_1.lean`: convex bodies in `ℝᵏ` of
diameter `≤ a` and total volume `≤ b` fit disjointly, after proper rigid motions, into a cube
`[0, c]ᵏ` with `c` depending only on `k, a, b` (`scottish_book_10_1_proper`; the main statement,
which allows any isometry, follows).

The proof was written before we read Kosiński's note and follows his two-step scheme; the constant
and the packing are different. It has two library parts.

* `Convex.exists_boundingBox`: each body `K` lies in a box (in some orthonormal frame) with
  half-sides `0 < dⱼ ≤ diam K` and `∏ dⱼ ≤ kᵏ vol K` (greedy simplex and Gram–Schmidt; Kosiński's
  Lemma 1 has `k!`, by projection along a diameter).
* `BoxPacking.exists_cube`: boxes with sides `≤ s` and total volume `≤ V` can be translated
  disjointly into a cube `[0, c]ᵏ`, `c = c(k, s, V)` (dyadic classes, induction on `k`, next fit;
  Kosiński's Lemma 2 also inducts on `k` and stacks slabs).

Each body is moved by `x ↦ b.repr (x - v₀) + τ`, which puts it into the closed box with coordinates
in `[tⱼ + dⱼ, tⱼ + 3dⱼ]`, inside the half-open box `[tⱼ, tⱼ + 4dⱼ)` placed by the packing. The frame
`b` is first adjusted to the standard orientation (this changes the sign of at most one vector and
keeps the box), so that `b.repr` has determinant `1`. For `k = 0` the hypothesis on the volumes
cannot hold (all bodies are the whole one-point space).
-/

open ScottishBook10_1 MeasureTheory Set Metric InnerProductSpace

namespace Funktor.ScottishBook10_1

/-- Dimension `0`: there is no sequence of bodies of finite total volume. -/
theorem not_tsum_le_of_dim_zero (K : ℕ → Set (EuclideanSpace ℝ (Fin 0)))
    (hK : ∀ n, (interior (K n)).Nonempty) (b : ℝ) :
    ¬ (∑' n, volume (K n)) ≤ ENNReal.ofReal b := by
  have huniv : ∀ n, K n = univ := fun n ↦ ((hK n).mono interior_subset).eq_univ
  have hpos : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) ≠ 0 :=
    (isOpen_univ.measure_pos volume univ_nonempty).ne'
  simp only [huniv, ENNReal.tsum_const_eq_top_of_ne_zero hpos, top_le_iff]
  exact ENNReal.ofReal_ne_top

/-- The coordinate map of an orthonormal basis of `ℝᵏ` with the standard orientation has
determinant `1`. -/
theorem det_repr_of_orientation_eq {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (hb : b.toBasis.orientation = (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation) :
    LinearMap.det b.repr.toLinearEquiv.toLinearMap = 1 := by
  set S := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  rw [← LinearMap.det_toMatrix S]
  have : LinearMap.toMatrix S S b.repr.toLinearEquiv.toLinearMap = b.toBasis.toMatrix S := by
    ext i j
    simp [S, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
  rw [this, ← Module.Basis.det_apply]
  simpa [S, OrthonormalBasis.coe_toBasis] using
    b.det_to_matrix_orthonormalBasis_of_same_orientation _ hb

/-- Entry 10.1 with proper rigid motions (orientation preserving). -/
theorem scottish_book_10_1_proper (k : ℕ) (a b : ℝ) :
    ∃ c : ℝ, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin k)),
      (∀ n, Convex ℝ (K n) ∧ IsCompact (K n) ∧ (interior (K n)).Nonempty) →
      (∀ n, Metric.diam (K n) ≤ a) → (∑' n, volume (K n)) ≤ ENNReal.ofReal b →
      ∃ g : ℕ → (EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ n, LinearMap.det ((g n).linear.toLinearMap) = 1) ∧
        Pairwise (fun i j ↦ Disjoint (g i '' K i) (g j '' K j)) ∧
        ∀ n, g n '' K n ⊆ {y | ∀ i, 0 ≤ y i ∧ y i ≤ c} := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun K hK _ hsum ↦ absurd hsum (not_tsum_le_of_dim_zero K (fun n ↦ (hK n).2.2) b)⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set s : ℝ := 4 * max a 0 + 1 with hs_def
  have hs : 0 < s := by positivity
  set V : ℝ := 4 ^ k * (k : ℝ) ^ k * max b 0 with hV_def
  have hV : 0 ≤ V := by positivity
  obtain ⟨c, hc⟩ := BoxPacking.exists_cube k hk hs hV
  refine ⟨c, fun K hK hdiam hsum ↦ ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  choose bb₀ v d hv hd0 hdK hbox₀ hvol using fun n ↦
    Convex.exists_boundingBox hfin hk (hK n).1 (hK n).2.1 (hK n).2.2
  -- the frames, adjusted to the standard orientation (at most one vector changes sign)
  set o := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation
  set bb : ℕ → OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := fun n ↦
    (bb₀ n).adjustToOrientation o
  have hbox : ∀ n, ∀ x ∈ K n, ∀ j, |⟪bb n j, x - v n⟫_ℝ| ≤ d n j := fun n x hx j ↦ by
    rcases (bb₀ n).adjustToOrientation_apply_eq_or_eq_neg o j with h | h <;>
      simp only [bb, h, inner_neg_left, abs_neg] <;> exact hbox₀ n x hx j
  -- the boxes for the packing: sides `4 dₙⱼ`
  have hr : ∀ n j, 0 ≤ 4 * d n j ∧ 4 * d n j ≤ s := fun n j ↦
    ⟨by linarith [hd0 n j], by linarith [hdK n j, hdiam n, le_max_left a 0]⟩
  have hrsum : ∑' n, ENNReal.ofReal (∏ j, 4 * d n j) ≤ ENNReal.ofReal V := by
    have e : ∀ n, ENNReal.ofReal (∏ j, 4 * d n j) =
        ENNReal.ofReal (4 ^ k) * ENNReal.ofReal (∏ j, d n j) := fun n ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    simp_rw [e]
    rw [ENNReal.tsum_mul_left]
    calc ENNReal.ofReal (4 ^ k) * ∑' n, ENNReal.ofReal (∏ j, d n j)
        ≤ ENNReal.ofReal (4 ^ k) * ∑' n, (k : ENNReal) ^ k * volume (K n) := by
          gcongr with n; exact hvol n
      _ = ENNReal.ofReal (4 ^ k) * ((k : ENNReal) ^ k * ∑' n, volume (K n)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (4 ^ k) * ((k : ENNReal) ^ k * ENNReal.ofReal (max b 0)) := by
          gcongr; exact hsum.trans (ENNReal.ofReal_le_ofReal (le_max_left b 0))
      _ = ENNReal.ofReal V := by
          rw [hV_def, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg k),
            ENNReal.ofReal_natCast, mul_assoc]
  obtain ⟨t, ht, hdisj⟩ := hc (fun n j ↦ 4 * d n j) hr hrsum
  -- the rigid motions
  let τ : ℕ → EuclideanSpace ℝ (Fin k) := fun n ↦ WithLp.toLp 2 fun j ↦ t n j + 2 * d n j
  let g : ℕ → (EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k)) := fun n ↦
    ((AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin k)) (-v n)).trans
      (bb n).repr.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin k)) (τ n))
  have hg : ∀ n x j, g n x j = t n j + 2 * d n j + ⟪bb n j, x - v n⟫_ℝ := fun n x j ↦ by
    simp [g, τ, OrthonormalBasis.repr_apply_apply, vadd_eq_add, neg_add_eq_sub, inner_sub_right]
  have hmem : ∀ n, ∀ x ∈ K n, ∀ j, t n j + d n j ≤ g n x j ∧ g n x j ≤ t n j + 3 * d n j :=
    fun n x hx j ↦ by
      have := abs_le.1 (hbox n x hx j)
      rw [hg]; constructor <;> linarith [this.1, this.2]
  refine ⟨g, fun n ↦ ?_, fun m n hmn ↦ ?_, fun n ↦ ?_⟩
  · have hlin : (g n).linear.toLinearMap = (bb n).repr.toLinearEquiv.toLinearMap := by
      ext x : 1; rfl
    rw [hlin]
    exact det_repr_of_orientation_eq _ ((bb₀ n).orientation_adjustToOrientation o)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hin : ∀ p z, z ∈ K p → (fun j ↦ g p z j) ∈ BoxPacking.box (t p) (fun j ↦ 4 * d p j) :=
      fun p z hz ↦ BoxPacking.mem_box.2 fun j ↦ by
        have := hmem p z hz j
        exact ⟨by linarith [hd0 p j], by linarith [hd0 p j]⟩
    have h1 := hin m x hx
    have h2 := hin n y hy
    rw [← hxy] at h1
    exact Set.disjoint_left.1 (hdisj hmn) h1 h2
  · rintro _ ⟨x, hx, rfl⟩ j
    have := hmem n x hx j
    have := ht n j
    exact ⟨by linarith [hd0 n j], by linarith [hd0 n j]⟩

theorem scottish_book_10_1 (k : ℕ) (a b : ℝ) :
    ∃ c : ℝ, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin k)),
      (∀ n, Convex ℝ (K n) ∧ IsCompact (K n) ∧ (interior (K n)).Nonempty) →
      (∀ n, Metric.diam (K n) ≤ a) → (∑' n, volume (K n)) ≤ ENNReal.ofReal b →
      ∃ g : ℕ → (EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k)),
        Pairwise (fun i j ↦ Disjoint (g i '' K i) (g j '' K j)) ∧
        ∀ n, g n '' K n ⊆ {y | ∀ i, 0 ≤ y i ∧ y i ≤ c} := by
  obtain ⟨c, hc⟩ := scottish_book_10_1_proper k a b
  exact ⟨c, fun K hK hd hs ↦ (hc K hK hd hs).imp fun _ h ↦ h.2⟩

example : type_of% @_root_.ScottishBook10_1.scottish_book_10_1 =
    type_of% @scottish_book_10_1 := rfl

example : type_of% @_root_.ScottishBook10_1.scottish_book_10_1.variants.proper =
    type_of% @scottish_book_10_1_proper := rfl

end Funktor.ScottishBook10_1
