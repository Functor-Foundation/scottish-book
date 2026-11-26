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

public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Permutations of a transcendence basis extend to automorphisms

`IsAlgClosed.exists_ringEquiv_apply_eq_of_isTranscendenceBasis`: every permutation of a
transcendence basis of an algebraically closed field extends to a ring automorphism (through the
isomorphism of algebraic closures). Used for Problem 39 of the Scottish Book (discontinuous
automorphisms of `ℂ`).
-/

@[expose] public section

open MvPolynomial

/-- Every permutation of a transcendence basis of an algebraically closed field extends to a ring
automorphism. -/
theorem IsAlgClosed.exists_ringEquiv_apply_eq_of_isTranscendenceBasis {R K ι : Type*} [CommRing R]
    [Field K] [Algebra R K] [IsAlgClosed K] {v : ι → K}
    (hv : IsTranscendenceBasis R v) (π : ι ≃ ι) : ∃ σ : K ≃+* K, ∀ i, σ (v i) = v (π i) := by
  set A := Algebra.adjoin R (Set.range v)
  have : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e : A ≃+* A :=
    (hv.1.aevalEquiv.symm.trans ((renameEquiv R π).trans hv.1.aevalEquiv)).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K K e, fun i ↦ ?_⟩
  have hvi : ∀ j, v j = algebraMap A K (hv.1.aevalEquiv (X j)) := fun j ↦ by
    rw [AlgebraicIndependent.algebraMap_aevalEquiv, aeval_X]
  rw [hvi i, IsAlgClosure.equivOfEquiv_algebraMap, hvi (π i)]
  congr 1
  simp [e]
