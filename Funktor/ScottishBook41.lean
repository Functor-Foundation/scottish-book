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
import FormalConjectures.ScottishBook.«41»
import FormalConjecturesForMathlib.Analysis.Normed.Module.SeparatedFamily
import Funktor.P41.Match
import Funktor.P41.Fin.Sep

/-!
# Scottish Book Problem 41: proof

No `3`-dimensional real normed space contains isometric copies of all `2`-dimensional real normed
spaces (Grünbaum 1958; for every finite dimension Bessaga 1958; our own proof, neither source was
read). Two steps:

* `NormedSpace.not_forall_nonempty_linearIsometry_of_separated` (library): a space of dimension
  `n + 1` has only an `n`-parameter family of hyperplanes, and nearby hyperplanes are almost
  isometric; so it cannot contain all members of a family that is `(n + 1)`-dimensional in the
  Banach–Mazur sense (Hausdorff dimension count).
* `Funktor.ScottishBook41.body_separated`: the octagons `conv {±e₁, ±e₂, ±(-t₁, t₀), ±(6/5, t₂)}`,
  `t` near `(1/2, 4/5, 3/2)`, form such a three-parameter family: a `μ`-isomorphism moves the
  exposed vertices by `O(μ - 1)`, only `±id` matches the vertices, so `dist s t ≤ 200 (μ - 1)`.

The finite-dimensional variant (`scottish_book_41.variants.finite_dimensional`, no
finite-dimensional space is universal for the planes) uses the same two steps with the general
library version for `k`-dimensional subspaces and, for `dim E = N`, the `2 (N + 1)`-parameter
family of polygons of `Funktor/P41/Fin/` (base vertices on the unit circle at angles
`2 ^ k / 2 ^ m`; the pairwise distinct areas of the base vertex triangles exclude every matching
but `± id`; the constants are positive lower bounds over finite sets and a radius from a filter
argument, with no numerics).
-/

namespace Funktor.ScottishBook41

open _root_.ScottishBook41 _root_.ScottishBook41.Octagon Set

/-- The octagon `P t` as a symmetric convex body. -/
noncomputable def body (t : Fin 3 → ℝ) : SymmetricConvexBody (Fin 2 → ℝ) :=
  .ofConvexHull (vert t) (vert_neg t) (convexHull_vert_mem_nhds t)

theorem finrank_body (t : Fin 3 → ℝ) : Module.finrank ℝ (body t).Space = 2 := by
  rw [SymmetricConvexBody.finrank_space, Module.finrank_fin_fun]

theorem interior_box_nonempty : (interior {t : Fin 3 → ℝ | InBox t}).Nonempty := by
  refine ⟨t₀, mem_interior.2 ⟨Metric.ball t₀ (1 / 100), fun t ht i => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  have := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 100)).1 (Metric.mem_ball.1 ht) i
  rw [Real.dist_eq] at this
  exact this.le

/-- The family `(body t).Space`, `t` in the box, is separated in the Banach–Mazur sense. -/
theorem body_separated (s : Fin 3 → ℝ) (hs : InBox s) (t : Fin 3 → ℝ) (ht : InBox t)
    (T : (body s).Space →ₗ[ℝ] (body t).Space) (μ : ℝ) (h₁ : ∀ x, ‖x‖ ≤ ‖T x‖)
    (h₂ : ∀ x, ‖T x‖ ≤ μ * ‖x‖) : 1 / 200 * dist s t ≤ μ - 1 := by
  let T' : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (body t).equiv.symm.toLinearMap ∘ₗ T ∘ₗ (body s).equiv.toLinearMap
  have hT' : ∀ x, T ((body s).equiv x) = (body t).equiv (T' x) := fun x => rfl
  have g₁ : ∀ x, gauge (P s) x ≤ gauge (P t) (T' x) := by
    intro x
    have := h₁ ((body s).equiv x)
    rwa [hT', SymmetricConvexBody.norm_equiv, SymmetricConvexBody.norm_equiv] at this
  have g₂ : ∀ x, gauge (P t) (T' x) ≤ μ * gauge (P s) x := by
    intro x
    have := h₂ ((body s).equiv x)
    rwa [hT', SymmetricConvexBody.norm_equiv, SymmetricConvexBody.norm_equiv] at this
  have hμ : 0 < μ := by
    by_contra hμ
    have hx : ((body s).equiv (vert s 0)) ≠ 0 := by
      rw [Ne, LinearEquiv.map_eq_zero_iff]
      intro h
      have := congr_fun h 0
      simp [vert, vx] at this
    have hpos := norm_pos_iff.2 hx
    have := (h₁ ((body s).equiv (vert s 0))).trans (h₂ _)
    nlinarith
  have := separated hs ht T' hμ g₁ g₂
  linarith

/-- **Scottish Book Problem 41 (Mazur), answered negatively (Grünbaum 1958).** No `3`-dimensional
real normed space contains isometric copies of all `2`-dimensional ones. Our own proof: the
three-parameter family of octagons `body t` is separated in the Banach–Mazur sense
(`body_separated`), and a `3`-dimensional space has only a two-parameter family of planes
(`NormedSpace.not_forall_nonempty_linearIsometry_of_separated`). -/
theorem scottish_book_41 :
    ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Module.finrank ℝ E = 3 ∧ IsUniversalForPlanes E := by
  rintro ⟨E, _, _, hE, hU⟩
  refine NormedSpace.not_forall_nonempty_linearIsometry_of_separated (n := 2) hE
    (fun t => (body t).Space) finrank_body interior_box_nonempty (c := 1 / 200) (by norm_num)
    (fun s hs t ht T μ h₁ h₂ => body_separated s hs t ht T μ h₁ h₂) ?_
  intro t _
  exact hU _ (finrank_body t)

/- ### The finite-dimensional variant -/

/-- The polygon `conv {± V t k}` of the `2n`-parameter family as a symmetric convex body. -/
noncomputable def finBody {n : ℕ} (t : Fin (n * 2) → ℝ) : SymmetricConvexBody (Fin 2 → ℝ) :=
  .ofConvexHull (ScottishBook41.Fin.vert t) (ScottishBook41.Fin.vert_neg t)
    (ScottishBook41.Fin.convexHull_vert_mem_nhds t)

theorem finrank_finBody {n : ℕ} (t : Fin (n * 2) → ℝ) :
    Module.finrank ℝ (finBody t).Space = 2 := by
  rw [SymmetricConvexBody.finrank_space, Module.finrank_fin_fun]

/-- For `n ≥ 1` the family `(finBody t).Space`, `‖t‖ ≤ ρ`, is separated in the Banach–Mazur
sense. -/
theorem finBody_separated {n : ℕ} (hn : 1 ≤ n) : ∃ ρ > 0, ∃ c > 0,
    ∀ s ∈ Metric.closedBall (0 : Fin (n * 2) → ℝ) ρ,
    ∀ t ∈ Metric.closedBall (0 : Fin (n * 2) → ℝ) ρ,
    ∀ (T : (finBody s).Space →ₗ[ℝ] (finBody t).Space) (μ : ℝ),
      (∀ x, ‖x‖ ≤ ‖T x‖) → (∀ x, ‖T x‖ ≤ μ * ‖x‖) → c * dist s t ≤ μ - 1 := by
  obtain ⟨ρ, hρ, c, hc, h⟩ := ScottishBook41.Fin.separated hn
  refine ⟨ρ, hρ, c, hc, fun s hs t ht T μ h₁ h₂ => ?_⟩
  rw [mem_closedBall_zero_iff] at hs ht
  let T' : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (finBody t).equiv.symm.toLinearMap ∘ₗ T ∘ₗ (finBody s).equiv.toLinearMap
  have hT' : ∀ x, T ((finBody s).equiv x) = (finBody t).equiv (T' x) := fun x => rfl
  have g₁ : ∀ x, gauge (convexHull ℝ (range (ScottishBook41.Fin.vert s))) x ≤
      gauge (convexHull ℝ (range (ScottishBook41.Fin.vert t))) (T' x) := by
    intro x
    have := h₁ ((finBody s).equiv x)
    rwa [hT', SymmetricConvexBody.norm_equiv, SymmetricConvexBody.norm_equiv] at this
  have g₂ : ∀ x, gauge (convexHull ℝ (range (ScottishBook41.Fin.vert t))) (T' x) ≤
      μ * gauge (convexHull ℝ (range (ScottishBook41.Fin.vert s))) x := by
    intro x
    have := h₂ ((finBody s).equiv x)
    rwa [hT', SymmetricConvexBody.norm_equiv, SymmetricConvexBody.norm_equiv] at this
  have hμ : 0 < μ := by
    by_contra hμ
    have hx : (finBody s).equiv ![1, 0] ≠ 0 := by
      rw [Ne, LinearEquiv.map_eq_zero_iff]
      intro h
      have := congr_fun h 0
      simp at this
    have hpos := norm_pos_iff.2 hx
    have := (h₁ ((finBody s).equiv ![1, 0])).trans (h₂ _)
    nlinarith
  exact h s t hs ht T' μ hμ g₁ g₂

/-- **Problem 41, finite-dimensional variant (Bessaga 1958).** No finite-dimensional real normed
space contains isometric copies of all `2`-dimensional real normed spaces. Our own proof: for
`dim E = N` the `2 (N + 1)`-parameter family of `2 (N + 3)`-gons `finBody t` (base vertices on
the unit circle at angles `2 ^ k / 2 ^ (N + 3)`, all but two moved freely) is separated in the
Banach–Mazur sense (`finBody_separated`: an almost isometry matches vertices, and the pairwise
distinct areas of the base vertex triangles force the matching to be `± id`), while `E` has only a
`2 (N - 2)`-parameter family of planes
(`NormedSpace.not_forall_nonempty_linearIsometry_of_separated_of_lt`). -/
theorem scottish_book_41.variants.finite_dimensional :
    ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      FiniteDimensional ℝ E ∧ IsUniversalForPlanes E := by
  rintro ⟨E, _, _, hfd, hU⟩
  obtain ⟨ρ, hρ, c, hc, hsep⟩ := finBody_separated (n := Module.finrank ℝ E + 1) (by omega)
  refine NormedSpace.not_forall_nonempty_linearIsometry_of_separated_of_lt (E := E) (k := 2)
    (d := (Module.finrank ℝ E + 1) * 2) (by omega) (fun t => (finBody t).Space) finrank_finBody
    (S := Metric.closedBall 0 ρ) ⟨0, ?_⟩ hc hsep ?_
  · exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ)
  · intro t _
    exact hU _ (finrank_finBody t)

/-- **Problem 41, the general part.** For every `k ≥ 2` no finite-dimensional real normed space
contains isometric copies of all `k`-dimensional ones: a plane `F` embeds isometrically into
`F × (Fin (k - 2) → ℝ)` (max norm), so the finite-dimensional variant applies. (Argument from an
independent review.) -/
theorem scottish_book_41.variants.k_dimensional (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E), FiniteDimensional ℝ E ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F], Module.finrank ℝ F = k →
        Nonempty (F →ₗᵢ[ℝ] E) := by
  rintro ⟨E, i1, i2, hfd, hU⟩
  refine scottish_book_41.variants.finite_dimensional ⟨E, i1, i2, hfd, fun F _ _ hF => ?_⟩
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  obtain ⟨φ⟩ := hU (F × (Fin (k - 2) → ℝ)) (by
    rw [Module.finrank_prod, hF, Module.finrank_fin_fun]; omega)
  exact ⟨φ.comp { toLinearMap := LinearMap.inl ℝ F _, norm_map' := fun x => by simp }⟩

end Funktor.ScottishBook41
