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

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Module.Cardinality
public import FormalConjecturesForMathlib.Topology.MetricSpace.Cardinality

/-!
# Cardinality of `ℚ_[p]` and of its algebraic closure

## Main statements

* `Padic.mk_eq_continuum`: `ℚ_[p]` has cardinality continuum.
* `PadicAlgCl.mk_eq_continuum`: so does its algebraic closure.
* `Complex.nonempty_ringEquiv_padicAlgCl`: `ℂ` is isomorphic, as a field, to the algebraic closure
  of `ℚ_[p]` (both are algebraically closed of characteristic zero and cardinality continuum).
-/

@[expose] public section

open Cardinal

universe u

/-- An algebraic extension of an infinite field has the same cardinality. -/
theorem Algebra.IsAlgebraic.cardinalMk_eq_of_infinite (K L : Type u) [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [Infinite K] : #L = #K :=
  le_antisymm ((cardinalMk_le_max K L).trans (max_le le_rfl (aleph0_le_mk K)))
    (mk_le_of_injective (algebraMap K L).injective)

variable (p : ℕ) [Fact p.Prime]

/-- `ℚ_[p]` has cardinality continuum. -/
theorem Padic.mk_eq_continuum : #ℚ_[p] = 𝔠 :=
  le_antisymm (mk_le_continuum_of_separableSpace ℚ_[p])
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p])

/-- The algebraic closure of `ℚ_[p]` has cardinality continuum. -/
theorem PadicAlgCl.mk_eq_continuum : #(PadicAlgCl p) = 𝔠 := by
  rw [Algebra.IsAlgebraic.cardinalMk_eq_of_infinite ℚ_[p], Padic.mk_eq_continuum]

/-- `ℂ` is isomorphic, as a field, to the algebraic closure of `ℚ_[p]`. -/
theorem Complex.nonempty_ringEquiv_padicAlgCl : Nonempty (ℂ ≃+* PadicAlgCl p) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [mk_complex]; exact aleph0_lt_continuum)
    (Cardinal.eq.1 (by rw [mk_complex, PadicAlgCl.mk_eq_continuum]))
