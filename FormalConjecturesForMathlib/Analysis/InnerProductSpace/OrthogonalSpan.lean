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

public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Orthogonal complements of spans and sums of orthonormal families

## Main results

* `Submodule.mem_orthogonal_span_iff`: a vector lies in the orthogonal complement of the span of a
  set iff it is orthogonal to every element of the set;
* `Orthonormal.sum_elim`: two orthonormal families that are orthogonal to each other form an
  orthonormal family indexed by the sum type.
-/

@[expose] public section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace Submodule

/-- A vector lies in `(span 𝕜 s)ᗮ` iff it is orthogonal to every element of `s`. -/
theorem mem_orthogonal_span_iff {s : Set E} {x : E} :
    x ∈ (span 𝕜 s)ᗮ ↔ ∀ u ∈ s, inner 𝕜 u x = 0 := by
  rw [← span_singleton_le_iff_mem, ← isOrtho_iff_le, isOrtho_comm, isOrtho_span]
  simp

end Submodule

/-- Two orthonormal families orthogonal to each other form an orthonormal family indexed by the
sum of their index types. -/
theorem Orthonormal.sum_elim {ι κ : Type*} {v : ι → E} {w : κ → E} (hv : Orthonormal 𝕜 v)
    (hw : Orthonormal 𝕜 w) (h : ∀ i j, inner 𝕜 (v i) (w j) = 0) :
    Orthonormal 𝕜 (Sum.elim v w) := by
  refine ⟨?_, ?_⟩
  · rintro (i | j)
    · exact hv.1 i
    · exact hw.1 j
  · rintro (i | j) (i' | j') hne
    · exact hv.2 fun h' ↦ hne (by rw [h'])
    · exact h i j'
    · exact inner_eq_zero_symm.1 (h i' j)
    · exact hw.2 fun h' ↦ hne (by rw [h'])
