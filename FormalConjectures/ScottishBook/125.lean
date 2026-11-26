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
# Scottish Book Problem 125 (L. Infeld)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 125.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 220 (no commentary).

Infeld's entry, marked as originating in physics, calls a "decent" function `f(x, y)` of two
variables a function satisfying *condition A*: there is a function `y = φ(x)` such that along the
curve `y = φ(x)`

  (1) `x f_x + y f_y = 0`,   (2) `4 f_x f_y = 1`.

The entry remarks that such a `φ` exists for functions of `x / y` and for `f = a x + b y` with
`a b = 1 / 4`, and asks whether the following criterion holds: for every `f` satisfying condition A
there is a function `F` of one variable with `F(x / φ(x)) = f(x, φ(x))`, except when
`f = a x + b y`.

**Status.** In the literal reading below the criterion is false, by an explicit example
(`Funktor/Open/P125/Main.lean`, in this repository; see the remark at the end). The statement is
therefore recorded as its negation. Whether the criterion Infeld intended holds is not
established: the 2015 edition has no commentary; our searches (Mauldin 1981 and 2015, Ulam 1960,
zbMATH, arXiv, the survey of Domoradzki, Stawiska and Zarichnyi, 2026) found no later discussion.
The category `research solved` records that the statement as written is proved; it should not be
presented as a solution of the entry.

**Reading.** The entry fixes neither the domain of `f`, nor that of `φ`, nor the regularity of `φ`
and `F`. We read "decent" as `C^∞` on an open set `U` of the plane, take `φ` continuous on a
nonempty open interval `I` with its graph in `U`, impose (1) and (2) at the points `(x, φ(x))`,
`x ∈ I`, and ask for an arbitrary `F : ℝ → ℝ` (no regularity), for every such curve `φ`.
Two consequences of this reading, recorded so that it can be judged:
* off the origin, (1) and (2) force `x φ(x) < 0`, so `x / φ(x)` is defined on the curve; Lean's
  convention `x / 0 = 0` matters only at the origin;
* if `x ↦ x / φ(x)` is injective on `I`, the required `F` always exists; and for `f = a x + b y`
  the curve of condition A lies on the line `a x + b y = 0`, where `f = 0`, so the exception
  in the entry is not needed in this reading. Infeld may have meant something stronger (for
  instance a relation holding identically rather than along one curve).

**Remark: the literal reading misses Infeld's intent.** Along the curve, (1) and (2) force
`∇f = λ (−y, x)` with `λ = ±1 / (2 √(−x y))`, so for a `C¹` curve the values of `f` on it are
determined by the curve up to sign and an additive constant, and nothing forces them to depend on
`x / φ(x)` only. The explicit example
proved in `Funktor/Open/P125/Main.lean` is `σ(x) = 2 − (x − 2) ^ 2`,
`f(x, y) = x ^ 3 / 6 − x + y / (2 σ(x))` on the strip `σ(x) > 0`, `φ(x) = −x σ(x) ^ 2`,
`I = (3/4, 13/4)`: along the curve `f_x = σ / 2` and `f_y = 1 / (2 σ)`, and `x / φ(x) = −1` at
`x = 1` and `x = 3`, while `f(1, φ(1)) = −4/3` and `f(3, φ(3)) = 0`. When `x / φ(x)` is one-to-one
the criterion is trivial, so the literal reading is either trivial or false; this strongly
suggests that Infeld meant something stronger (for instance (1) holding identically, which gives
`f = F(x / y)` directly, or `F(x / y)` itself satisfying condition A along the same `φ`). We do not
record these readings, since the entry does not fix one. The entry introduces `φ` by "there is" in
condition A and reuses it in the criterion; we read the criterion for every such curve. In the other
literal reading (for some such curve) the example does not refute it (on `(2, 13/4)` the map
`x ↦ x / φ(x)` is one-to-one), and that reading is close to trivial as well.
-/

@[expose] public section

namespace ScottishBook125

open scoped ContDiff

/-- The partial derivative `∂f/∂x` of `f : ℝ × ℝ → ℝ` at `p`. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- The partial derivative `∂f/∂y` of `f : ℝ × ℝ → ℝ` at `p`. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- Infeld's condition A for `f` along the curve `y = φ(x)`, `x ∈ I`: at every point
`(x, φ(x))` we have `x f_x + y f_y = 0` and `4 f_x f_y = 1`. -/
def ConditionA (f : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, x * partialX f (x, φ x) + φ x * partialY f (x, φ x) = 0 ∧
    4 * partialX f (x, φ x) * partialY f (x, φ x) = 1

/--
Infeld's criterion, in the literal reading explained in the module docstring, fails: it is not
true that for every `f` which is `C^∞` on an open set `U ⊆ ℝ²` and not of the form `a x + b y`
(with `a b = 1 / 4`) on `U`, and every `φ` continuous on a nonempty open interval `I`, with graph in
`U`, such that condition A holds along `y = φ(x)`, there is a function `F` with
`F(x / φ(x)) = f(x, φ(x))` for all `x ∈ I`.

Proved in `Funktor/Open/P125/Main.lean` (`main`) by an explicit example; this is a remark on the
literal reading, not a solution of the entry (see the module docstring).
-/
@[category research solved, AMS 26]
theorem scottish_book_125 :
    ¬ ∀ (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ),
      IsOpen U → ContDiffOn ℝ ∞ f U →
      (¬ ∃ a b : ℝ, a * b = 1 / 4 ∧ ∀ p ∈ U, f p = a * p.1 + b * p.2) →
      IsOpen I → I.Nonempty → Convex ℝ I → ContinuousOn φ I →
      (∀ x ∈ I, (x, φ x) ∈ U) → ConditionA f φ I →
      ∃ F : ℝ → ℝ, ∀ x ∈ I, F (x / φ x) = f (x, φ x) := by
  sorry

/-- Sanity check (the example in the entry): `f = x / 2 + y / 2` satisfies condition A along the
line `y = -x`. -/
@[category test, AMS 26]
theorem conditionA_linear :
    ConditionA (fun p ↦ p.1 / 2 + p.2 / 2) (fun x ↦ -x) Set.univ := by
  have hf : (fun p : ℝ × ℝ ↦ p.1 / 2 + p.2 / 2) =
      ⇑((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    ext p; simp; ring
  have hd : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ ↦ p.1 / 2 + p.2 / 2) p =
      (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro p; rw [hf, ContinuousLinearMap.fderiv]
  intro x _
  simp only [partialX, partialY, hd]
  simp
  norm_num

/-- Sanity check: along the curve of condition A, the linear example is constant (`= 0`), so the
required `F` exists for it (here `F = 0`). -/
@[category test, AMS 26]
theorem linear_exists_F :
    ∃ F : ℝ → ℝ, ∀ x : ℝ, F (x / (fun x : ℝ ↦ -x) x) =
      (fun p : ℝ × ℝ ↦ p.1 / 2 + p.2 / 2) (x, (fun x : ℝ ↦ -x) x) :=
  ⟨fun _ ↦ 0, fun x ↦ by ring⟩

end ScottishBook125
