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
import FormalConjectures.ScottishBook.«46»
import FormalConjecturesForMathlib.Topology.Homotopy.SphereLift

/-!
# Scottish Book Problem 46: the sphere of a Banach space is unicoherent

Proof of `ScottishBook46.scottish_book_46`. Eilenberg's addendum derives the answer from a theorem
of Borsuk and, for linear spaces, from his own theorem in [Ei36]. We use the lifting route: every
map from the sphere to the circle lifts through the covering `ℝ → S¹` of Mathlib, and a connected
space with this property is unicoherent. We have not compared our argument with [Ei36].

* From the library (`Topology/Homotopy/SphereLift`): the sphere `S` is locally path-connected
  (a retract of `E \ {0}`); `S \ {q}` is contractible, by `(s, x) ↦ ((1 - s) x - s q) / ‖…‖`, which
  never vanishes and never hits `q`; for `rank E ≥ 3`, `S \ {q, -q}` is connected (the normalized
  complement of the line `ℝq`, of codimension at least two); hence every continuous `f : S → S¹`
  lifts to `ℝ` (`SphereLift.exists_lift`): the lifts on `S \ {q}` and `S \ {-q}` differ on the
  connected intersection by a constant in `2πℤ`.
* `SphereLift.isConnected_inter_of_lifts`: if `Y = A ∪ B` with `A`, `B` closed and connected and
  `A ∩ B = C ⊔ D` were a separation, `f = exp(2πi ρ)` on `A` (with `ρ = 0` on `C`, `ρ = 1` on `D`)
  and `f = 1` on `B` would lift to `g`; `g` is constant on `B` and `g - 2πρ` is constant on `A`,
  which is impossible.
* `scottish_book_46`: pull `A` and `B` back to the subtype of the sphere.

## References

* [Ei36] S. Eilenberg, *Transformations continues en circonférence et la topologie du plan*,
  Fund. Math. 26 (1936), 61–112.
-/

open Set Metric Topology

namespace Funktor.ScottishBook46

open SphereLift

open _root_.ScottishBook46 in
/-- **Problem 46**: the unit sphere of a real Banach space of dimension at least three is
unicoherent. -/
theorem scottish_book_46 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : 3 ≤ Module.rank ℝ E) : IsUnicoherent (Metric.sphere (0 : E) 1) := by
  refine ⟨isConnected_sphere hE, fun A B hAc hBc hA hB hAB ↦ ?_⟩
  have hAS : A ⊆ sphere (0 : E) 1 := hAB ▸ subset_union_left
  have hBS : B ⊆ sphere (0 : E) 1 := hAB ▸ subset_union_right
  have : ConnectedSpace (Sph E) := isConnected_iff_connectedSpace.1 (isConnected_sphere hE)
  -- connectedness of a subset of the sphere is the same in `E` and in the subtype
  have hcon : ∀ T : Set E, T ⊆ sphere (0 : E) 1 →
      (IsConnected ((↑) ⁻¹' T : Set (Sph E)) ↔ IsConnected T) := fun T hT ↦ by
    have e : ((↑) '' ((↑) ⁻¹' T : Set (Sph E)) : Set E) = T := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hT]
    conv_rhs => rw [← e]
    simp only [IsConnected, image_nonempty, IsInducing.subtypeVal.isPreconnected_image]
  have key := isConnected_inter_of_lifts (exists_lift hE)
    (hAc.preimage continuous_subtype_val) (hBc.preimage continuous_subtype_val)
    ((hcon A hAS).2 hA) ((hcon B hBS).2 hB)
    (by rw [← preimage_union, hAB, Subtype.coe_preimage_self])
  rwa [← preimage_inter, hcon _ (inter_subset_left.trans hAS)] at key

end Funktor.ScottishBook46
