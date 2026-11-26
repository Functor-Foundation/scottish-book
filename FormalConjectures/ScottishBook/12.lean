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
# Scottish Book Problem 12 (S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 12.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 66–69 (solution by
  C. E. Burgess, using the notion of tangent plane from Problem 156).
- H. G. Bothe, *Differenzierbare Flächen sind zahm*, Math. Nachr. 43 (1970), 161–180.
-/

@[expose] public section

namespace ScottishBook12

open InnerProductGeometry

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `V` (a plane through the origin, translated to `q`) is tangent to `S` at `q` in the sense of
Problem 156: for every `ε > 0` there is a ball around `q` such that every line joining `q` to a point
of `S` in that ball (other than `q`) makes an angle less than `ε` with the plane. -/
def IsTangentPlane (S : Set E3) (q : E3) (V : Submodule ℝ E3) : Prop :=
  Module.finrank ℝ V = 2 ∧ ∀ ε > 0, ∃ δ > 0, ∀ p ∈ S, p ≠ q → dist p q < δ →
    ∃ w ∈ V, angle (p - q) w < ε

/-- `S` has a tangent plane at each of its points. -/
def HasTangentPlanes (S : Set E3) : Prop := ∀ q ∈ S, ∃ V, IsTangentPlane S q V

/-- `S` has a continuous family of tangent planes: a unique tangent plane `T q` at each point `q`,
depending continuously on `q` (every nonzero vector of `T q'` makes a small angle with `T q` when
`q'` is close to `q`). -/
def HasContinuousTangentPlanes (S : Set E3) : Prop :=
  ∃ T : E3 → Submodule ℝ E3, (∀ q ∈ S, ∀ V, IsTangentPlane S q V ↔ V = T q) ∧
    ∀ q ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ q' ∈ S, dist q' q < δ →
      ∀ w' ∈ T q', w' ≠ 0 → ∃ w ∈ T q, angle w' w < ε

/-- `S` is a topological 2-sphere. -/
def IsTopologicalSphere (S : Set E3) : Prop := Nonempty (S ≃ₜ Metric.sphere (0 : E3) 1)

/-- `S` is tame: some homeomorphism of space carries it onto the round sphere. -/
def IsTame (S : Set E3) : Prop := ∃ h : E3 ≃ₜ E3, h '' S = Metric.sphere 0 1

/--
(a) A topological 2-sphere `S` in space has a tangent plane at every point. Is `S` equivalent to the
round sphere, i.e. tame?

Negative with the notion of tangent plane of Problem 156: Burgess's wild sphere for part (b) has a
tangent plane at every point (Mauldin 2015). For differentiable surfaces the answer is positive
(Bothe 1970); the notion of tangent plane is the modelling choice here.
-/
@[category research solved, question, AMS 57]
theorem scottish_book_12.parts.a :
    ¬ ∀ S : Set E3, IsTopologicalSphere S → HasTangentPlanes S → IsTame S := by
  sorry

/--
(b) The same for a sphere with a continuously varying tangent plane.

Negative: Burgess describes a wild sphere, built like Alexander's horned sphere, with a continuous
family of tangent planes in the sense of Problem 156 (Mauldin 2015). If moreover the normal line
pierces the sphere at each point, the sphere is tame.
-/
@[category research solved, question, AMS 57]
theorem scottish_book_12.parts.b :
    ¬ ∀ S : Set E3, IsTopologicalSphere S → HasContinuousTangentPlanes S → IsTame S := by
  sorry

end ScottishBook12
