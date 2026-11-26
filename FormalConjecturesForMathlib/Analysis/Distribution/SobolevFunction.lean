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

public import Mathlib.Analysis.Distribution.Sobolev

/-!
# Functions in the Sobolev space `H^s`

Mathlib defines `TemperedDistribution.MemSobolev s p f` for a tempered distribution `f`
(the Bessel potential of order `s` of `f` is an `Lᵖ` function). This file adds the bridge for
functions: `MeasureTheory.MemSobolevFun s f` says that `f : E → F` is square integrable and the
tempered distribution of its `L²` class lies in `H^s = W^{s,2}`. For integer `s = k ≥ 0` this is the
space of `L²` functions whose distributional derivatives up to order `k` are in `L²` (mathematically;
this characterisation is not formalised here).

## Main declarations

* `MeasureTheory.MemSobolevFun`: `f ∈ H^s(E, F)`.
* `MeasureTheory.memSobolevFun_zero_iff`: `H⁰ = L²`.
* `MeasureTheory.MemSobolevFun.mono`: `H^s ⊆ H^{s'}` for `s' ≤ s`.
* `SchwartzMap.memSobolevFun`: Schwartz functions lie in every `H^s`.
-/

@[expose] public noncomputable section

open TemperedDistribution ENNReal
open scoped SchwartzMap

namespace MeasureTheory

section normed

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A function `f : E → F` belongs to the Sobolev space `H^s = W^{s,2}`: it is square integrable
and the tempered distribution of its `L²` class is a Sobolev distribution of order `s` in Mathlib's
sense (`TemperedDistribution.MemSobolev s 2`). -/
def MemSobolevFun (s : ℝ) (f : E → F) : Prop :=
  ∃ hf : MemLp f 2 volume, MemSobolev s 2 ((hf.toLp f : Lp F 2 volume) : 𝓢'(E, F))

theorem MemSobolevFun.memLp {s : ℝ} {f : E → F} (hf : MemSobolevFun s f) : MemLp f 2 volume :=
  hf.1

/-- `H⁰ = L²`. -/
theorem memSobolevFun_zero_iff {f : E → F} : MemSobolevFun 0 f ↔ MemLp f 2 volume := by
  refine ⟨fun h ↦ h.memLp, fun hf ↦ ⟨hf, memSobolev_zero_iff.2 ⟨hf.toLp f, rfl⟩⟩⟩

variable (E F) in
/-- The zero function lies in every `H^s`. -/
theorem memSobolevFun_zero (s : ℝ) : MemSobolevFun s (0 : E → F) := by
  refine ⟨MemLp.zero, ?_⟩
  have h0 : (MemLp.zero.toLp (0 : E → F) : Lp F 2 volume) = 0 := MemLp.toLp_zero _
  have h1 : Lp.toTemperedDistribution (0 : Lp F 2 volume) = (0 : 𝓢'(E, F)) :=
    map_zero (Lp.toTemperedDistributionCLM F volume 2)
  simp [h0, h1]

end normed

section inner

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `H^s ⊆ H^{s'}` for `s' ≤ s`. -/
theorem MemSobolevFun.mono {s s' : ℝ} (h : s' ≤ s) {f : E → F}
    (hf : MemSobolevFun s f) : MemSobolevFun s' f :=
  ⟨hf.1, hf.2.mono h⟩

end inner

end MeasureTheory

/-- Schwartz functions lie in every Sobolev space `H^s`. -/
theorem SchwartzMap.memSobolevFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (s : ℝ) (f : 𝓢(E, F)) : MeasureTheory.MemSobolevFun s (f : E → F) := by
  refine ⟨f.memLp 2 MeasureTheory.volume, ?_⟩
  have : ((f.memLp 2 MeasureTheory.volume).toLp (f : E → F) : MeasureTheory.Lp F 2
      MeasureTheory.volume) = f.toLp 2 MeasureTheory.volume := rfl
  rw [this, MeasureTheory.Lp.toTemperedDistribution_toLp_eq]
  exact f.memSobolev
