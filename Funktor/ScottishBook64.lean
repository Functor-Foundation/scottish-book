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
import FormalConjectures.ScottishBook.«64»

/-!
# Scottish Book Problem 64: separation of convex bodies

Proofs of `ScottishBook64.scottish_book_64` and of Eidelheit's strengthening
`ScottishBook64.scottish_book_64.variants.eidelheit`: separate the (open, convex, disjoint)
interiors by the geometric Hahn–Banach theorem, then pass to closures, using that a convex set
with interior points lies in the closure of its interior. Also the strict separation of convex
sets at positive distance (`variants.strict`).
-/

open ScottishBook64

namespace Funktor.ScottishBook64

/-- Eidelheit's addendum. Closedness and boundedness of the bodies are not used: separate the
open interiors, then pass to the closure of the interior, which contains the body. -/
theorem scottish_book_64_eidelheit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set E) (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hint : Disjoint (interior A) (interior B)) :
    ∃ (f : E →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ a ∈ A, f a ≤ c) ∧ ∀ b ∈ B, c ≤ f b := by
  obtain ⟨hAc, -, -, ⟨a, ha⟩⟩ := hA
  obtain ⟨hBc, -, -, ⟨b, hb⟩⟩ := hB
  obtain ⟨f, u, hfA, hfB⟩ := geometric_hahn_banach_open_open hAc.interior isOpen_interior
    hBc.interior isOpen_interior hint
  have key {S : Set E} (hS : Convex ℝ S) (hi : (interior S).Nonempty) {p : E → Prop}
      (hp : IsClosed {x | p x}) (h : ∀ x ∈ interior S, p x) : ∀ x ∈ S, p x := fun x hx ↦
    closure_minimal h hp <| hS.closure_interior_eq_closure_of_nonempty_interior hi ▸
      subset_closure hx
  refine ⟨f, u, fun hf ↦ ?_, key hAc ⟨a, ha⟩ (isClosed_le f.continuous continuous_const)
    fun x hx ↦ (hfA x hx).le, key hBc ⟨b, hb⟩ (isClosed_le continuous_const f.continuous)
    fun x hx ↦ (hfB x hx).le⟩
  have := (hfA a ha).trans (hfB b hb)
  simp [hf] at this

@[nolint unusedArguments] -- the type is fixed by the statement of the problem
theorem scottish_book_64 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A B : Set E) (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hdist : ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    ∃ (f : E →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ a ∈ A, f a ≤ c) ∧ ∀ b ∈ B, c ≤ f b := by
  refine scottish_book_64_eidelheit E A B hA hB ?_
  obtain ⟨δ, hδ, h⟩ := hdist
  refine Set.disjoint_left.2 fun x hxA hxB ↦ ?_
  have := h x (interior_subset hxA) x (interior_subset hxB)
  rw [dist_self] at this
  linarith

open Set Pointwise in
/-- Strict separation of convex sets at positive distance: enlarge both by the open ball of radius
`δ / 2`, separate the open enlargements, and use a short vector `w` with `f w > 0` as a margin. -/
theorem scottish_book_64_strict (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set E) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hdist : ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    ∃ (f : E →L[ℝ] ℝ) (c d : ℝ), c < d ∧ (∀ a ∈ A, f a ≤ c) ∧ ∀ b ∈ B, d ≤ f b := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨0, -1, 0, by norm_num, by simp, by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨0, 0, 1, by norm_num, by simp, by simp⟩
  obtain ⟨δ, hδ, h⟩ := hdist
  set r := δ / 2 with hrδ
  have hr : 0 < r := by positivity
  have hdisj : Disjoint (A + Metric.ball 0 r) (B + Metric.ball 0 r) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, u, hu, rfl⟩ ⟨b, hb, v, hv, hab⟩
    rw [mem_ball_zero_iff] at hu hv
    have h1 := h a ha b hb
    have hab' : b + v = a + u := hab
    rw [dist_eq_norm, show a - b = v - u from by
      rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← hab']; abel] at h1
    linarith [norm_sub_le v u]
  obtain ⟨f, u, hfA, hfB⟩ := geometric_hahn_banach_open_open (hA.add (convex_ball 0 r))
    Metric.isOpen_ball.add_left (hB.add (convex_ball 0 r)) Metric.isOpen_ball.add_left hdisj
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hf : f ≠ 0 := by
    intro hf
    have h1 := hfA a₀ ⟨a₀, ha₀, 0, Metric.mem_ball_self hr, add_zero _⟩
    have h2 := hfB b₀ ⟨b₀, hb₀, 0, Metric.mem_ball_self hr, add_zero _⟩
    simp only [hf, zero_apply] at h1 h2
    linarith
  obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf
    rcases lt_or_gt_of_ne hv with hv | hv
    · exact ⟨-v, by simpa using hv⟩
    · exact ⟨v, hv⟩
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (by rintro rfl; simp at hv)
  set w := (r / 2 / ‖v‖) • v
  have hw : ‖w‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne']
    linarith
  have hfw : 0 < f w := by
    simp only [w, map_smul, smul_eq_mul]; positivity
  refine ⟨f, u - f w, u + f w, by linarith, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have := hfA (a + w) ⟨a, ha, w, mem_ball_zero_iff.2 hw, rfl⟩
    rw [map_add] at this; linarith
  · have := hfB (b + -w) ⟨b, hb, -w, mem_ball_zero_iff.2 (by rwa [norm_neg]), rfl⟩
    rw [map_add, map_neg] at this; linarith

end Funktor.ScottishBook64
