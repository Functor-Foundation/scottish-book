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

public import FormalConjecturesForMathlib.Topology.UniformSpace.TotallyBoundedPi
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Totally bounded sets of bounded functions on a discrete space

On a discrete space `ι`, a set of bounded functions `ι →ᵇ E` is totally bounded as soon as its
pointwise images are totally bounded and its elements are uniformly small outside finite sets; with
values in a proper seminormed group it suffices that the set be bounded.
This is the standard criterion for total boundedness in `ℓ^∞` and `c₀` (bounded with uniformly
small tails), a substitute for the Arzelà–Ascoli theorem (which needs a compact domain) on a
non-compact discrete domain, where equicontinuity is automatic.

## Main results

* `BoundedContinuousFunction.totallyBounded_of_forall_finset`: a set `s ⊆ ι →ᵇ E` with totally
  bounded pointwise images such that for every `ε > 0` all `f ∈ s` satisfy `‖f x‖ ≤ ε` outside a
  common finite set is totally bounded.
* `BoundedContinuousFunction.totallyBounded_of_isBounded_of_forall_finset`: the same for a bounded
  set, when `E` is proper.

The proof approximates by extensions by zero (`BoundedContinuousFunction.extendByZero`,
`BoundedContinuousFunction.dist_extendByZero_le`) of a finite net of the restrictions to a finite
set (`BoundedContinuousFunction.totallyBounded_image_restrict_finset`).

Used in the proof of the Montel variant of Scottish Book Problem 26
(`Funktor/ScottishBook26.lean`).
-/

@[expose] public section

namespace BoundedContinuousFunction

open Metric

variable {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [SeminormedAddCommGroup E]

/- ### Extension by zero and restriction to a finite set -/

/-- The bounded function on a discrete space extending a function on a finite set `F` by zero. -/
def extendByZero [DecidableEq ι] (F : Finset ι) (g : F → E) : ι →ᵇ E :=
  ofNormedAddCommGroupDiscrete (fun x ↦ if hx : x ∈ F then g ⟨x, hx⟩ else 0) ‖g‖ fun x ↦ by
    split_ifs
    · exact norm_le_pi_norm g _
    · simp

/-- The values of `extendByZero F g`: `g x` on `F` and `0` outside. -/
@[simp]
theorem extendByZero_apply [DecidableEq ι] (F : Finset ι) (g : F → E) (x : ι) :
    extendByZero F g x = if hx : x ∈ F then g ⟨x, hx⟩ else 0 :=
  rfl

/-- A bounded function on a discrete space which is `δ`-small outside a finite set `F` and whose
restriction to `F` is `δ`-close to `g` is `δ`-close to the extension of `g` by zero. -/
theorem dist_extendByZero_le [DecidableEq ι] {F : Finset ι} {f : ι →ᵇ E} {g : F → E} {δ : ℝ}
    (hfg : dist (fun x : F ↦ f x) g ≤ δ) (hf : ∀ x ∉ F, ‖f x‖ ≤ δ) :
    dist f (extendByZero F g) ≤ δ := by
  refine (dist_le (dist_nonneg.trans hfg)).2 fun x ↦ ?_
  by_cases hx : x ∈ F
  · rw [extendByZero_apply, dif_pos hx]
    exact (dist_le_pi_dist (fun x : F ↦ f x) g ⟨x, hx⟩).trans hfg
  · rw [extendByZero_apply, dif_neg hx, dist_zero_right]
    exact hf x hx

omit [DiscreteTopology ι] in
/-- If the pointwise images of a set of bounded functions are totally bounded, then so is the set
of its restrictions to a finite set `F`. -/
theorem totallyBounded_image_restrict_finset {s : Set (ι →ᵇ E)}
    (hs : ∀ x, TotallyBounded ((fun f : ι →ᵇ E ↦ f x) '' s)) (F : Finset ι) :
    TotallyBounded ((fun (f : ι →ᵇ E) (x : F) ↦ f x) '' s) := by
  refine (TotallyBounded.univ_pi fun x : F ↦ hs x).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  exact Set.mem_univ_pi.2 fun x ↦ ⟨f, hf, rfl⟩

/- ### Total boundedness -/

/-- A set of bounded functions on a discrete space whose pointwise images are totally bounded and
whose elements are uniformly small outside finite sets is totally bounded. -/
theorem totallyBounded_of_forall_finset {s : Set (ι →ᵇ E)}
    (hs : ∀ x, TotallyBounded ((fun f : ι →ᵇ E ↦ f x) '' s))
    (h : ∀ ε > 0, ∃ F : Finset ι, ∀ f ∈ s, ∀ x ∉ F, ‖f x‖ ≤ ε) : TotallyBounded s := by
  classical
  rw [totallyBounded_iff]
  intro ε hε
  obtain ⟨F, hF⟩ := h (ε / 2) (by positivity)
  obtain ⟨t, ht, hts⟩ :=
    totallyBounded_iff.1 (totallyBounded_image_restrict_finset hs F) (ε / 2) (by positivity)
  refine ⟨extendByZero F '' t, ht.image _, fun f hf ↦ ?_⟩
  obtain ⟨g, hg, hfg⟩ : ∃ g ∈ t, dist (fun x : F ↦ f x) g < ε / 2 := by
    simpa using hts ⟨f, hf, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨extendByZero F g, ⟨g, hg, rfl⟩, ?_⟩
  rw [mem_ball]
  exact (dist_extendByZero_le hfg.le (hF f hf)).trans_lt (by linarith)

/-- With values in a proper space: a bounded set of bounded functions on a discrete space whose
elements are uniformly small outside finite sets is totally bounded. -/
theorem totallyBounded_of_isBounded_of_forall_finset [ProperSpace E] {s : Set (ι →ᵇ E)}
    (hs : Bornology.IsBounded s)
    (h : ∀ ε > 0, ∃ F : Finset ι, ∀ f ∈ s, ∀ x ∉ F, ‖f x‖ ≤ ε) : TotallyBounded s := by
  refine totallyBounded_of_forall_finset (fun x ↦ ?_) h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hs
  have hb : Bornology.IsBounded ((fun f : ι →ᵇ E ↦ f x) '' s) :=
    isBounded_iff_forall_norm_le.2 ⟨C, Set.forall_mem_image.2 fun f hf ↦
      (norm_coe_le_norm f x).trans (hC f hf)⟩
  exact hb.isCompact_closure.totallyBounded.subset subset_closure

end BoundedContinuousFunction
