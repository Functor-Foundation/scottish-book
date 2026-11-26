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

public import FormalConjecturesForMathlib.Analysis.Normed.Module.SchauderBasisMap

/-!
# Small perturbations of a Schauder basis

If `b` is a Schauder basis of a Banach space `E` and `y` is a sequence with
`∑ ‖b.coord n‖ * ‖y n - b n‖ < 1`, then `y` is again a Schauder basis: it is the image of `b`
under the isomorphism `1 + ∑ (b.coord n) (·) • (y n - b n)` (Neumann series). This is the classical
stability theorem of Krein, Milman and Rutman (1940). As a consequence, a Schauder basis can be
chosen inside any set whose closure contains the original basis vectors, e.g. any dense set.

## Main statements

* `SchauderBasis.exists_eq_of_tsum_lt_one`
* `SchauderBasis.exists_forall_mem_of_mem_closure`
-/

@[expose] public section

namespace SchauderBasis

open ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- **Stability of Schauder bases** (Krein–Milman–Rutman): if `∑ ‖b.coord n‖ * ‖y n - b n‖ < 1`,
then `y` is a Schauder basis. -/
theorem exists_eq_of_tsum_lt_one (b : SchauderBasis 𝕜 E) (y : ℕ → E)
    (hs : Summable fun n ↦ ‖b.coord n‖ * ‖y n - b n‖)
    (hlt : ∑' n, ‖b.coord n‖ * ‖y n - b n‖ < 1) :
    ∃ b' : SchauderBasis 𝕜 E, ⇑b' = y := by
  set A : ℕ → E →L[𝕜] E := fun n ↦ (b.coord n).smulRight (y n - b n) with hAdef
  have hnorm : Summable fun n ↦ ‖A n‖ := by simpa [hAdef] using hs
  have hA : Summable A := hnorm.of_norm
  set K := ∑' n, A n
  have hK : ‖-K‖ < 1 := by
    rw [norm_neg]
    exact (norm_tsum_le_tsum_norm hnorm).trans_lt (by simpa [hAdef] using hlt)
  have hKb : ∀ j, K (b j) = y j - b j := by
    intro j
    have h1 := hA.hasSum.mapL (apply 𝕜 E (b j))
    have h2 : HasSum (fun n ↦ (apply 𝕜 E (b j)) (A n)) (y j - b j) := by
      convert hasSum_single (f := fun n ↦ (apply 𝕜 E (b j)) (A n)) j (fun n hn ↦ ?_) using 1
      · simp [hAdef, b.ortho]
      · simp [hAdef, b.ortho, hn]
    simpa using h1.unique h2
  let e := ContinuousLinearEquiv.unitsEquiv 𝕜 E (Units.oneSub (-K) hK)
  refine ⟨b.map e, funext fun j ↦ ?_⟩
  rw [GeneralSchauderBasis.map_apply, ContinuousLinearEquiv.unitsEquiv_apply]
  show (1 - -K) (b j) = y j
  rw [sub_neg_eq_add, add_apply, one_apply_eq_self, hKb]
  abel

/-- If every vector of a Schauder basis lies in the closure of `H`, then there is a Schauder basis
with all vectors in `H`. -/
theorem exists_forall_mem_of_mem_closure (b : SchauderBasis 𝕜 E) (H : Set E)
    (hH : ∀ n, b n ∈ closure H) : ∃ b' : SchauderBasis 𝕜 E, ∀ n, b' n ∈ H := by
  have hε : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ (n + 2) / (‖b.coord n‖ + 1) := fun n ↦ by positivity
  choose y hyH hyd using fun n ↦ Metric.mem_closure_iff.1 (hH n) _ (hε n)
  have hle : ∀ n, ‖b.coord n‖ * ‖y n - b n‖ ≤ 1 / 4 * (1 / 2 : ℝ) ^ n := by
    intro n
    have hc := norm_nonneg (b.coord n)
    have h1 : ‖y n - b n‖ ≤ (1 / 2 : ℝ) ^ (n + 2) / (‖b.coord n‖ + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact (hyd n).le
    rw [le_div_iff₀ (by positivity)] at h1
    have : ‖b.coord n‖ * ‖y n - b n‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      nlinarith [norm_nonneg (y n - b n)]
    exact this.trans_eq (by ring)
  have hg : Summable fun n : ℕ ↦ 1 / 4 * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left _
  have hs := hg.of_nonneg_of_le (fun _ ↦ by positivity) hle
  obtain ⟨b', hb'⟩ := exists_eq_of_tsum_lt_one b y hs <| by
    calc _ ≤ ∑' n : ℕ, 1 / 4 * (1 / 2 : ℝ) ^ n := hs.tsum_le_tsum hle hg
      _ = 1 / 2 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
      _ < 1 := by norm_num
  exact ⟨b', fun n ↦ hb' ▸ hyH n⟩

/-- A Schauder basis can be chosen inside any dense set. -/
theorem exists_forall_mem_of_dense (b : SchauderBasis 𝕜 E) {H : Set E} (hH : Dense H) :
    ∃ b' : SchauderBasis 𝕜 E, ∀ n, b' n ∈ H :=
  b.exists_forall_mem_of_mem_closure H fun _ ↦ hH.closure_eq ▸ Set.mem_univ _

end SchauderBasis
