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

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 156 (A. J. Ward)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 156.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 254 (no commentary).
- A. J. Ward, *The differentiable parametrization of a surface*, Proc. London Math. Soc. (2) 50
  (1948), 409–422 (a necessary and sufficient condition for a parametrization differentiable at a
  single point).
- H. Federer, *Measure and area*, Bull. Amer. Math. Soc. 58 (1952), 306–378 (Carathéodory's
  measure: convex coverings weighted by the largest projection; bounded ratio to Hausdorff
  measure).

Ward's entry: a surface `x = f(u, v)`, `y = g(u, v)`, `z = h(u, v)` with `f, g, h` continuous and
one-to-one in `(u, v)` has a tangent plane in the geometric sense at each of its points. Is there a
representation `x = f₁(u, v)`, `y = g₁(u, v)`, `z = h₁(u, v)` of the same surface whose partial
derivatives exist and whose three Jacobians are not all zero, except on a set `N` of parameter
values whose image on the surface has surface measure zero in Carathéodory's sense? The plane `P`
is tangent to `S` at `q` if for every `ε > 0` there is a ball around `q` such that the line from `q`
to any other point of `S` in the ball makes an angle less than `ε` with `P`.

**Status.** We have not established the status of this entry. The 2015 edition has no commentary.
Ward (1948) gives a condition, necessary and sufficient, for a parametrization differentiable at a
single point, and names the corresponding question for all points of a given set as a natural
further problem, from which we infer that the entry was open in 1948. We found no later
publication settling it. The category `research open` records only that we know no answer; this
statement should not be submitted upstream before the status is settled.

**Reading.** The parameter domain is an open set `D ⊆ ℝ²` (the entry does not specify it). "The
same surface" means the same image in `ℝ³`; the new parametrization is again continuous and
one-to-one on an open parameter domain `D'`, like the given one. We read "except for a set `N`" as
applying to both requirements: at every point of `D' \ N` the six partial derivatives exist and the
three Jacobians `∂(g₁, h₁)/∂(u, v)`, `∂(h₁, f₁)/∂(u, v)`, `∂(f₁, g₁)/∂(u, v)` are not all zero.
The variant `everywhere_partials` asks for partial derivatives at every point of `D'`. Surface
measure in Carathéodory's sense is `OuterMeasure.caratheodoryMeasure (ℝ³) 2` (coverings by convex
sets of small diameter, each weighted by the largest area of its orthogonal projections onto
planes). By Federer (1952) its ratio to the two-dimensional Hausdorff measure is bounded, so the
null sets, which are all that matter here, are those of `μH[2]`. The tangent plane is the notion
`IsTangentPlane` of Problem 12 (repeated here so that the file stands alone). A tangent plane in
this sense need not be unique: at the vertex of the horn `y² + z² = x⁴`, `x ≥ 0`, every plane
containing the `x`-axis is tangent. The entry only asks for some tangent plane at each point, and
`IsWardSurface` does the same.
-/

@[expose] public section

namespace ScottishBook156

open InnerProductGeometry MeasureTheory

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The point `(f(p), g(p), h(p))` of the surface with parameter `p = (u, v)`. -/
noncomputable def surf (f g h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ³ := !₂[f p, g p, h p]

/-- The plane `V` (a two-dimensional subspace, translated to `q`) is tangent to `S` at `q` in the
geometric sense of the entry: for every `ε > 0` there is a ball around `q` such that every line
from `q` to another point of `S` in the ball makes an angle less than `ε` with the plane. -/
def IsTangentPlane (S : Set ℝ³) (q : ℝ³) (V : Submodule ℝ ℝ³) : Prop :=
  Module.finrank ℝ V = 2 ∧ ∀ ε > 0, ∃ δ > 0, ∀ p ∈ S, p ≠ q → dist p q < δ →
    ∃ w ∈ V, angle (p - q) w < ε

/-- Both partial derivatives of `F` exist at `p`. -/
def HasPartials (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ (fun u ↦ F (u, p.2)) p.1 ∧ DifferentiableAt ℝ (fun v ↦ F (p.1, v)) p.2

/-- The partial derivative `∂F/∂u` at `p`. -/
noncomputable def partialU (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun u ↦ F (u, p.2)) p.1

/-- The partial derivative `∂F/∂v` at `p`. -/
noncomputable def partialV (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun v ↦ F (p.1, v)) p.2

/-- The Jacobian `∂(F, G)/∂(u, v)` at `p`. -/
noncomputable def jacobian (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU F p * partialV G p - partialV F p * partialU G p

/-- The hypothesis of the entry: `(f, g, h)` is continuous and one-to-one on the open set `D`, and
its image has a tangent plane in the geometric sense at each point. -/
def IsWardSurface (D : Set (ℝ × ℝ)) (f g h : ℝ × ℝ → ℝ) : Prop :=
  IsOpen D ∧ ContinuousOn (surf f g h) D ∧ Set.InjOn (surf f g h) D ∧
    ∀ q ∈ surf f g h '' D, ∃ V, IsTangentPlane (surf f g h '' D) q V

/-- The conclusion of the entry for the surface `S`: a continuous one-to-one parametrization of `S`
on an open domain `D'`, and an exceptional set `N ⊆ D'` whose image on `S` has Carathéodory surface
measure zero, such that off `N` the partial derivatives exist (at every point of `D'` if
`everywhere` holds) and the three Jacobians are not all zero. -/
def HasGoodParametrization (S : Set ℝ³) (everywhere : Prop) : Prop :=
  ∃ (D' : Set (ℝ × ℝ)) (f₁ g₁ h₁ : ℝ × ℝ → ℝ) (N : Set (ℝ × ℝ)),
    IsOpen D' ∧ ContinuousOn (surf f₁ g₁ h₁) D' ∧ Set.InjOn (surf f₁ g₁ h₁) D' ∧
    surf f₁ g₁ h₁ '' D' = S ∧ N ⊆ D' ∧
    OuterMeasure.caratheodoryMeasure ℝ³ 2 (surf f₁ g₁ h₁ '' N) = 0 ∧
    (everywhere → ∀ p ∈ D', HasPartials f₁ p ∧ HasPartials g₁ p ∧ HasPartials h₁ p) ∧
    ∀ p ∈ D' \ N, HasPartials f₁ p ∧ HasPartials g₁ p ∧ HasPartials h₁ p ∧
      (jacobian g₁ h₁ p ≠ 0 ∨ jacobian h₁ f₁ p ≠ 0 ∨ jacobian f₁ g₁ p ≠ 0)

/-- Does every continuous one-to-one surface with a geometric tangent plane at each point admit a
parametrization with partial derivatives and not all Jacobians zero, outside a set of parameters
whose image has Carathéodory surface measure zero?
Status not established (see the module docstring); the reading is ours. -/
@[category research open, AMS 26 28 53]
theorem scottish_book_156 :
    ∀ (D : Set (ℝ × ℝ)) (f g h : ℝ × ℝ → ℝ),
      IsWardSurface D f g h → HasGoodParametrization (surf f g h '' D) False := by
  sorry

/-- Variant: the partial derivatives of the new parametrization are required at every parameter
value; only the condition on the Jacobians may fail on `N`. -/
@[category research open, AMS 26 28 53]
theorem scottish_book_156.variants.everywhere_partials :
    ∀ (D : Set (ℝ × ℝ)) (f g h : ℝ × ℝ → ℝ),
      IsWardSurface D f g h → HasGoodParametrization (surf f g h '' D) True := by
  sorry

/-- The plane `z = 0` as a surface `(u, v, 0)`. -/
noncomputable abbrev planeSurf : ℝ × ℝ → ℝ³ := surf Prod.fst Prod.snd 0

/-- Sanity check: the hypothesis is satisfiable: the plane `z = 0` is a Ward surface. -/
@[category test, AMS 53]
theorem scottish_book_156.test_hypothesis_plane :
    IsWardSurface Set.univ Prod.fst Prod.snd 0 := by
  have hc : Continuous planeSurf := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine ⟨isOpen_univ, hc.continuousOn, ?_, ?_⟩
  · rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    have h0 := congrArg (fun x : ℝ³ => x 0) h
    have h1 := congrArg (fun x : ℝ³ => x 1) h
    simp [surf] at h0 h1
    simp [h0, h1]
  · rintro q ⟨p₀, -, rfl⟩
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    have he : e₂ ≠ 0 := by
      intro h; have := congrArg (fun x : ℝ³ => x 2) h; simp [e₂] at this
    refine ⟨(ℝ ∙ e₂)ᗮ, ?_, fun ε hε => ⟨1, one_pos, ?_⟩⟩
    · have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
      exact Submodule.finrank_orthogonal_span_singleton he
    rintro _ ⟨p, -, rfl⟩ hne -
    refine ⟨planeSurf p - planeSurf p₀, ?_, ?_⟩
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [e₂, surf, EuclideanSpace.inner_single_left]
    · rw [angle_self (sub_ne_zero.2 hne)]; exact hε

/-- Sanity check: the conclusion holds for the plane `z = 0`, parametrized by itself with `N = ∅`
(all partial derivatives exist and `∂(f₁, g₁)/∂(u, v) = 1`). -/
@[category test, AMS 53]
theorem scottish_book_156.test_conclusion_plane :
    HasGoodParametrization (planeSurf '' Set.univ) True := by
  have hc : Continuous planeSurf := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hinj : Set.InjOn planeSurf Set.univ := by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    have h0 := congrArg (fun x : ℝ³ => x 0) h
    have h1 := congrArg (fun x : ℝ³ => x 1) h
    simp [surf] at h0 h1
    simp [h0, h1]
  have hp : ∀ p : ℝ × ℝ, HasPartials Prod.fst p ∧ HasPartials Prod.snd p ∧
      HasPartials (0 : ℝ × ℝ → ℝ) p := by
    intro p
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp
  refine ⟨Set.univ, Prod.fst, Prod.snd, 0, ∅, isOpen_univ, hc.continuousOn, hinj, rfl,
    Set.empty_subset _, by simp, fun _ p _ => hp p, fun p _ => ⟨(hp p).1, (hp p).2.1, (hp p).2.2,
    Or.inr (Or.inr ?_)⟩⟩
  simp [jacobian, partialU, partialV]

end ScottishBook156
