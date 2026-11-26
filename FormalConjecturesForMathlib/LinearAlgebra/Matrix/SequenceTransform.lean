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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Defs.Filter

/-!
# Infinite matrices acting on sequences: row-finite and normal matrices

An infinite matrix `T : ℕ → ℕ → R` acts on sequences by `(T x)ₙ = ∑ᶠ m, tₙₘ xₘ`; this is the
setting of Toeplitz (matrix) summation methods. For a row-finite matrix the sum is finite and the
action is linear. A *normal* matrix (in the sense of summability theory, not `A Aᴴ = Aᴴ A`) is lower
triangular with nonzero diagonal; over a field it acts bijectively on all sequences, its inverse is
given by forward substitution, and both the matrix and its inverse are *causal*: the first `j + 1`
terms of the output depend only on the first `j + 1` terms of the input.

## Main definitions

* `SequenceTransform.RowFinite T`: every row of `T` has finitely many nonzero entries.
* `SequenceTransform.apply T x`: the sequence `T x`.
* `SequenceTransform.applyₗ`: `apply T` as a linear map, for row-finite `T`.
* `SequenceTransform.field T`: the summability field, the sequences `x` with `T x` convergent.
* `SequenceTransform.IsNormal D`: `D` is lower triangular with nonzero diagonal.
* `SequenceTransform.solve D y`: forward substitution, the solution `x` of `D x = y`.

## Main statements

* `SequenceTransform.IsNormal.apply_solve`, `IsNormal.solve_apply`, `IsNormal.bijective`:
  `solve D` inverts `apply D`.
* `SequenceTransform.IsNormal.eq_of_apply_eq`, `IsNormal.solve_eq_of_eq`: causality.
* `SequenceTransform.IsNormal.solveₗ`: `solve D` as a linear map.
-/

@[expose] public section

open Finset Filter Topology

namespace SequenceTransform

variable {R : Type*}

section Semiring

variable [CommSemiring R]

/-- A matrix `T = (tₙₘ)` is row-finite: each row has finitely many nonzero entries. -/
def RowFinite (T : ℕ → ℕ → R) : Prop := ∀ n, {m | T n m ≠ 0}.Finite

/-- The sequence `T x`, `(T x)ₙ = ∑ᶠ m, tₙₘ xₘ` (a finite sum for row-finite `T`). -/
noncomputable def apply (T : ℕ → ℕ → R) (x : ℕ → R) : ℕ → R := fun n ↦ ∑ᶠ m, T n m * x m

/-- The summability field of `T`: the sequences `x` with `T x` convergent. -/
def field [TopologicalSpace R] (T : ℕ → ℕ → R) : Set (ℕ → R) :=
  {x | ∃ L, Tendsto (apply T x) atTop (𝓝 L)}

theorem apply_eq_sum {T : ℕ → ℕ → R} {n : ℕ} {s : Finset ℕ} (h : ∀ m ∉ s, T n m = 0)
    (x : ℕ → R) : apply T x n = ∑ m ∈ s, T n m * x m := by
  unfold apply
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  by_contra hms
  exact hm (by simp [h m hms])

theorem RowFinite.apply_eq_sum {T : ℕ → ℕ → R} (hT : RowFinite T) (x : ℕ → R) (n : ℕ) :
    apply T x n = ∑ m ∈ (hT n).toFinset, T n m * x m :=
  SequenceTransform.apply_eq_sum (fun m hm ↦ by simpa using hm) x

theorem RowFinite.apply_add {T : ℕ → ℕ → R} (hT : RowFinite T) (x y : ℕ → R) :
    apply T (x + y) = apply T x + apply T y := by
  funext n
  simp only [Pi.add_apply, hT.apply_eq_sum, mul_add, sum_add_distrib]

theorem RowFinite.apply_smul {T : ℕ → ℕ → R} (hT : RowFinite T) (c : R) (x : ℕ → R) :
    apply T (c • x) = c • apply T x := by
  funext n
  simp only [Pi.smul_apply, smul_eq_mul, hT.apply_eq_sum, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_left_comm]

/-- `apply T` as a linear map, for a row-finite `T`. -/
noncomputable def applyₗ {T : ℕ → ℕ → R} (hT : RowFinite T) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun := apply T
  map_add' := hT.apply_add
  map_smul' := hT.apply_smul

@[simp]
theorem applyₗ_apply {T : ℕ → ℕ → R} (hT : RowFinite T) (x : ℕ → R) :
    applyₗ hT x = apply T x := rfl

/-- A normal matrix: lower triangular with nonzero diagonal. -/
def IsNormal (D : ℕ → ℕ → R) : Prop := (∀ n m, n < m → D n m = 0) ∧ ∀ n, D n n ≠ 0

theorem IsNormal.rowFinite {D : ℕ → ℕ → R} (hD : IsNormal D) : RowFinite D := fun n ↦
  (Set.finite_Iic n).subset fun m hm ↦ by
    by_contra h; exact hm (hD.1 n m (lt_of_not_ge h))

theorem IsNormal.apply_eq {D : ℕ → ℕ → R} (hD : IsNormal D) (x : ℕ → R) (n : ℕ) :
    apply D x n = ∑ m ∈ range n, D n m * x m + D n n * x n := by
  rw [SequenceTransform.apply_eq_sum (s := range (n + 1)), sum_range_succ]
  intro m hm
  exact hD.1 n m (by simp at hm; omega)

end Semiring

section Field

variable [Field R] {D : ℕ → ℕ → R}

/-- Forward substitution: the solution `x` of `D x = y` for a normal matrix `D`. -/
noncomputable def solve (D : ℕ → ℕ → R) (y : ℕ → R) (j : ℕ) : R :=
  (y j - ∑ m : Fin j, D j m * solve D y m) / D j j
termination_by j
decreasing_by exact m.isLt

theorem solve_eq (D : ℕ → ℕ → R) (y : ℕ → R) (j : ℕ) :
    solve D y j = (y j - ∑ m ∈ range j, D j m * solve D y m) / D j j := by
  rw [solve, Fin.sum_univ_eq_sum_range (fun m ↦ D j m * solve D y m)]

theorem IsNormal.apply_solve (hD : IsNormal D) (y : ℕ → R) : apply D (solve D y) = y := by
  funext n
  rw [hD.apply_eq, solve_eq D y n, mul_div_cancel₀ _ (hD.2 n)]
  ring

/-- Causality: if `D x` and `D x'` agree up to `j`, so do `x` and `x'`. -/
theorem IsNormal.eq_of_apply_eq (hD : IsNormal D) {x x' : ℕ → R} {j : ℕ}
    (h : ∀ i ≤ j, apply D x i = apply D x' i) : ∀ i ≤ j, x i = x' i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have e := h i hi
    rw [hD.apply_eq, hD.apply_eq] at e
    have hs : ∑ m ∈ range i, D i m * x m = ∑ m ∈ range i, D i m * x' m :=
      sum_congr rfl fun m hm ↦ by rw [ih m (mem_range.1 hm) (by simp at hm; omega)]
    rw [hs, add_left_cancel_iff] at e
    exact mul_left_cancel₀ (hD.2 i) e

theorem IsNormal.injective (hD : IsNormal D) : Function.Injective (apply D) := fun _ _ h ↦
  funext fun i ↦ hD.eq_of_apply_eq (j := i) (fun k _ ↦ congrFun h k) i le_rfl

theorem IsNormal.bijective (hD : IsNormal D) : Function.Bijective (apply D) :=
  ⟨hD.injective, fun y ↦ ⟨solve D y, hD.apply_solve y⟩⟩

theorem IsNormal.solve_apply (hD : IsNormal D) (x : ℕ → R) : solve D (apply D x) = x :=
  hD.injective (hD.apply_solve _)

/-- `solve D` is causal. -/
theorem IsNormal.solve_eq_of_eq (hD : IsNormal D) {y y' : ℕ → R} {j : ℕ}
    (h : ∀ i ≤ j, y i = y' i) : ∀ i ≤ j, solve D y i = solve D y' i :=
  hD.eq_of_apply_eq fun i hi ↦ by rw [hD.apply_solve, hD.apply_solve]; exact h i hi

theorem IsNormal.solve_add (hD : IsNormal D) (y y' : ℕ → R) :
    solve D (y + y') = solve D y + solve D y' :=
  hD.injective (by rw [hD.rowFinite.apply_add, hD.apply_solve, hD.apply_solve, hD.apply_solve])

theorem IsNormal.solve_smul (hD : IsNormal D) (c : R) (y : ℕ → R) :
    solve D (c • y) = c • solve D y :=
  hD.injective (by rw [hD.rowFinite.apply_smul, hD.apply_solve, hD.apply_solve])

/-- `solve D` as a linear map, for a normal `D`. -/
noncomputable def IsNormal.solveₗ (hD : IsNormal D) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun := solve D
  map_add' := hD.solve_add
  map_smul' := hD.solve_smul

@[simp]
theorem IsNormal.solveₗ_apply (hD : IsNormal D) (y : ℕ → R) : hD.solveₗ y = solve D y := rfl

/-- The solution of `D x = e_m` vanishes below `m`. -/
theorem IsNormal.solve_single_eq_zero (hD : IsNormal D) {m i : ℕ} (hi : i < m) (c : R) :
    solve D (Pi.single m c) i = 0 := by
  have h0 : solve D 0 = 0 := map_zero hD.solveₗ
  rw [hD.solve_eq_of_eq (y' := 0) (j := i) (fun k hk ↦ by
    rw [Pi.single_apply, if_neg (by omega), Pi.zero_apply]) i le_rfl, h0, Pi.zero_apply]

end Field

end SequenceTransform
