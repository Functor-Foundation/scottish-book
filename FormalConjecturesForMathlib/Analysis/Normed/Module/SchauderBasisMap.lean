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

public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The image of a Schauder basis under an isomorphism

A continuous linear equivalence `e : X ≃L[𝕜] Y` carries a Schauder basis `b` of `X` to the Schauder
basis `e ∘ b` of `Y`, with coordinate functionals `b.coord n ∘ e⁻¹`.

## Main definitions

* `GeneralSchauderBasis.map`
-/

@[expose] public section

namespace GeneralSchauderBasis

variable {β 𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {L : SummationFilter β}

/-- The image of a Schauder basis under a continuous linear equivalence. -/
noncomputable def map (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) :
    GeneralSchauderBasis β 𝕜 Y L where
  basis n := e (b n)
  coord n := (b.coord n).comp (e.symm : Y →L[𝕜] X)
  ortho i j := by simpa using b.ortho i j
  expansion x := by simpa using (b.expansion (e.symm x)).mapL (e : X →L[𝕜] Y)

@[simp]
theorem map_apply (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) (n : β) :
    b.map e n = e (b n) := rfl

@[simp]
theorem map_coord (b : GeneralSchauderBasis β 𝕜 X L) (e : X ≃L[𝕜] Y) (n : β) :
    (b.map e).coord n = (b.coord n).comp (e.symm : Y →L[𝕜] X) := rfl

end GeneralSchauderBasis
