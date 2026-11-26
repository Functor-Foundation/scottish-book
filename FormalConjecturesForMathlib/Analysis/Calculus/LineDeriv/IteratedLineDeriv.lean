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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Iterated line derivatives of functions

For a function `f : E → F` and directions `m : Fin n → E`, `iteratedLineDeriv 𝕜 m f` is the
function `x ↦ ∂_{m 0} ∂_{m 1} ⋯ ∂_{m (n - 1)} f (x)`, computed pointwise with `lineDeriv`. It
exists for every function (it is `0` wherever one of the line derivatives does not exist), which is
what one needs to state classical hypotheses such as "the partial derivatives of order `≤ r` exist
almost everywhere". The convention for the order of the directions is that of
`LineDeriv.iteratedLineDerivOp`: the direction `m (n - 1)` is applied first.

## Main declarations

* `iteratedLineDeriv 𝕜 m f`: the pointwise iterated line derivative.
* `ContDiff.iteratedLineDeriv_eq`: for a function of class `C^N` and `n ≤ N`, it is the iterated
  Fréchet derivative applied to the directions, `x ↦ iteratedFDeriv 𝕜 n f x m`.
* `ContDiff.continuous_iteratedLineDeriv`: hence it is continuous.
-/

@[expose] public section

open Fin

section IteratedLineDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- The iterated line derivative `∂_{m 0} ∂_{m 1} ⋯ ∂_{m (n - 1)} f` of a function `f : E → F`,
computed pointwise with `lineDeriv` (so it is `0` wherever one of the line derivatives does not
exist). The direction `m (n - 1)` is applied first, as in `LineDeriv.iteratedLineDerivOp`. -/
noncomputable def iteratedLineDeriv : {n : ℕ} → (Fin n → E) → (E → F) → E → F
  | 0, _, f => f
  | _ + 1, m, f => fun x ↦ lineDeriv 𝕜 (iteratedLineDeriv (tail m) f) x (m 0)

@[simp]
theorem iteratedLineDeriv_zero (m : Fin 0 → E) (f : E → F) : iteratedLineDeriv 𝕜 m f = f := rfl

theorem iteratedLineDeriv_succ {n : ℕ} (m : Fin (n + 1) → E) (f : E → F) :
    iteratedLineDeriv 𝕜 m f = fun x ↦ lineDeriv 𝕜 (iteratedLineDeriv 𝕜 (tail m) f) x (m 0) := rfl

theorem iteratedLineDeriv_one (m : Fin 1 → E) (f : E → F) :
    iteratedLineDeriv 𝕜 m f = fun x ↦ lineDeriv 𝕜 f x (m 0) := rfl

@[simp]
theorem iteratedLineDeriv_const {n : ℕ} (m : Fin (n + 1) → E) (c : F) :
    iteratedLineDeriv 𝕜 m (fun _ ↦ c) = 0 := by
  induction n with
  | zero => funext x; simp [iteratedLineDeriv_one, lineDeriv]
  | succ n ih =>
    rw [iteratedLineDeriv_succ, ih]
    funext x; simp [lineDeriv]

end IteratedLineDeriv

section ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped ContDiff

/-- For a function of class `C^N`, the iterated line derivative of order `n ≤ N` is the iterated
Fréchet derivative applied to the directions. -/
theorem ContDiff.iteratedLineDeriv_eq {N : WithTop ℕ∞} {f : E → F} (hf : ContDiff 𝕜 N f) {n : ℕ}
    (hn : n ≤ N) (m : Fin n → E) :
    iteratedLineDeriv 𝕜 m f = fun x ↦ iteratedFDeriv 𝕜 n f x m := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    have hn' : (n : WithTop ℕ∞) ≤ N := le_trans (by exact_mod_cast n.le_succ) hn
    rw [iteratedLineDeriv_succ, ih hn' (tail m)]
    funext x
    have hlt : (n : WithTop ℕ∞) < N :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hn
    have hd : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 n f) x :=
      (hf.differentiable_iteratedFDeriv hlt).differentiableAt
    have hd' : DifferentiableAt 𝕜 (fun y ↦ iteratedFDeriv 𝕜 n f y (tail m)) x :=
      (ContinuousMultilinearMap.apply 𝕜 _ F (tail m)).differentiableAt.comp x hd
    rw [hd'.lineDeriv_eq_fderiv, iteratedFDeriv_succ_apply_left]
    exact fderiv_continuousMultilinear_apply_const_apply hd _ _

/-- The iterated line derivatives of a function of class `C^N` of order `n ≤ N` are continuous. -/
theorem ContDiff.continuous_iteratedLineDeriv {N : WithTop ℕ∞} {f : E → F} (hf : ContDiff 𝕜 N f)
    {n : ℕ} (hn : n ≤ N) (m : Fin n → E) : Continuous (iteratedLineDeriv 𝕜 m f) := by
  rw [hf.iteratedLineDeriv_eq hn]
  exact (ContinuousMultilinearMap.apply 𝕜 _ F m).continuous.comp
    (hf.continuous_iteratedFDeriv hn)
