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

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Maps of a ball onto itself

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 3). Intended location: next to the
connectedness of balls in normed spaces (`Mathlib/Analysis/Normed/Module/Convex.lean`).

If `f` is continuous on the closed ball `closedBall c r` of a proper real normed space, maps the open
ball into itself, maps the sphere outside the open ball, and the image of the open ball is open
(for instance by the inverse function theorem), then `f` maps the open ball onto itself. This is the
topological half of the "no `C¹` retraction" step in the analytic proof of Brouwer's fixed point
theorem (Milnor, Rogers); the injectivity half is `AntilipschitzWith.add_lipschitzWith`, already in
Mathlib.
-/

@[expose] public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A map continuous on a closed ball, sending the open ball into itself and the sphere outside it,
with open image of the open ball, maps the open ball onto itself. -/
theorem Metric.image_ball_eq_ball_of_isOpen {f : E → E} {c : E} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (closedBall c r)) (hopen : IsOpen (f '' ball c r))
    (hmaps : MapsTo f (ball c r) (ball c r)) (hsph : ∀ x ∈ sphere c r, f x ∉ ball c r) :
    f '' ball c r = ball c r := by
  have hK : IsCompact (f '' closedBall c r) := (isCompact_closedBall c r).image_of_continuousOn hcont
  have hsub : ball c r ⊆ f '' ball c r ∪ (f '' closedBall c r)ᶜ := by
    intro y hy
    by_cases hyK : y ∈ f '' closedBall c r
    · obtain ⟨x, hx, rfl⟩ := hyK
      left
      by_cases hxb : x ∈ ball c r
      · exact mem_image_of_mem f hxb
      · have hxs : x ∈ sphere c r := by
          rw [mem_sphere, ← mem_closedBall.1 hx |>.antisymm (not_lt.1 hxb)]
        exact absurd hy (hsph x hxs)
    · exact Or.inr hyK
  have hdisj : Disjoint (f '' ball c r) (f '' closedBall c r)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)
  have hne : (ball c r ∩ f '' ball c r).Nonempty :=
    ⟨f c, hmaps (mem_ball_self hr), mem_image_of_mem f (mem_ball_self hr)⟩
  exact Subset.antisymm (image_subset_iff.2 hmaps)
    ((convex_ball c r).isPreconnected.subset_left_of_subset_union hopen hK.isClosed.isOpen_compl
      hdisj hsub hne)
