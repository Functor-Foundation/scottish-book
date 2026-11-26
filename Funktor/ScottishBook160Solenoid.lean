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
import FormalConjectures.ScottishBook.«160»

/-!
# Scottish Book Problem 160 (2): a connected metric group that is not path connected

Proof of `ScottishBook160.scottish_book_160.parts.ii` with the dyadic solenoid (the example of the
commentary), details in our words. `Sol = {z : ℕ → S¹ | z (n + 1)² = z n}` is a subgroup of a
countable product of circles, hence a metrizable topological group. The line
`φ t = (exp (i t / 2ⁿ))ₙ` is continuous with dense image (each finite set of coordinates of a point
of `Sol` is matched exactly by `t = 2ᴺ r`), so `Sol` is connected. A path in `Sol` from `1` lifts
coordinatewise to `ℝ` through the covering `exp : ℝ → S¹`; uniqueness of lifts forces the lift of
coordinate `n` to be the lift of coordinate `0` divided by `2ⁿ`, so every point reachable from `1`
lies on the line. The point with coordinates `exp (2π i (4ⁿ - 1) / (3 · 2ⁿ))` (the `2`-adic number
`-1/3`) does not: the parameter would be `2π T` with `T` an integer and `3 T + 1` divisible by every
`2ⁿ`.
-/

open ScottishBook160

namespace Funktor.ScottishBook160Solenoid

open Topology Set Real

/-- The dyadic solenoid. -/
def Sol : Subgroup (ℕ → Circle) where
  carrier := {z | ∀ n, z (n + 1) ^ 2 = z n}
  mul_mem' {a b} ha hb n := by
    simp only [Pi.mul_apply, mul_pow]
    rw [ha n, hb n]
  one_mem' n := by simp
  inv_mem' {a} ha n := by
    simp only [Pi.inv_apply, inv_pow]
    rw [ha n]

lemma sol_iter {z : ℕ → Circle} (hz : z ∈ Sol) (n k : ℕ) : z (n + k) ^ (2 ^ k) = z n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, hz (n + k), ih]

lemma exp_div_pow (t : ℝ) (n : ℕ) : Circle.exp (t / 2 ^ (n + 1)) ^ 2 = Circle.exp (t / 2 ^ n) := by
  rw [← Circle.exp_natCast_mul]
  congr 1
  rw [pow_succ]
  push_cast
  field_simp

/-- The line `t ↦ (exp (i t / 2ⁿ))ₙ` in the solenoid. -/
noncomputable def φ (t : ℝ) : Sol := ⟨fun n ↦ Circle.exp (t / 2 ^ n), fun n ↦ exp_div_pow t n⟩

lemma continuous_φ : Continuous φ :=
  Continuous.subtype_mk (continuous_pi fun _ ↦
    Circle.exp.continuous.comp (continuous_id.div_const _)) _

lemma denseRange_φ : DenseRange φ := by
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨x, hxU⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hIV⟩ := isOpen_pi_iff.mp hV (x : ℕ → Circle) hxU
  set N := I.sup id
  obtain ⟨r, hr⟩ := Circle.exp_surjective ((x : ℕ → Circle) N)
  refine ⟨φ (2 ^ N * r), hIV fun n hn ↦ ?_, mem_range_self _⟩
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnN
  have hval : (φ (2 ^ N * r) : ℕ → Circle) n = (x : ℕ → Circle) n := by
    rw [← sol_iter x.2 n k, ← hk, ← hr, ← Circle.exp_natCast_mul]
    change Circle.exp (2 ^ N * r / 2 ^ n) = _
    congr 1
    rw [hk, pow_add]
    push_cast
    field_simp
  change (φ (2 ^ N * r) : ℕ → Circle) n ∈ u n
  rw [hval]
  exact (hu n hn).2

lemma connectedSpace_Sol : ConnectedSpace Sol := by
  have h := (isConnected_range continuous_φ).closure
  rw [denseRange_φ.closure_range] at h
  exact connectedSpace_iff_univ.mpr h

/-- The parameters `(4ⁿ - 1) / (3 · 2ⁿ)` of the bad point. -/
noncomputable def a (n : ℕ) : ℝ := (((2 : ℝ) ^ n) ^ 2 - 1) / (3 * 2 ^ n)

lemma two_mul_a (n : ℕ) : 2 * a (n + 1) = a n + ((2 ^ n : ℕ) : ℤ) := by
  unfold a
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma exp_add_int (x : ℝ) (m : ℤ) : Circle.exp (x + m * (2 * π)) = Circle.exp x := by
  rw [Circle.exp_add, Circle.exp_eq_one.mpr ⟨m, rfl⟩, mul_one]

/-- The point `-1/3` of the solenoid. -/
noncomputable def xbad : Sol := ⟨fun n ↦ Circle.exp (2 * π * a n), fun n ↦ by
  rw [← Circle.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (2 * π * a (n + 1)) =
    2 * π * a n + ((2 ^ n : ℕ) : ℤ) * (2 * π) by
      rw [show ((2 : ℕ) : ℝ) * (2 * π * a (n + 1)) = 2 * π * (2 * a (n + 1)) by push_cast; ring,
        two_mul_a]
      ring]
  exact exp_add_int _ _⟩

lemma xbad_notMem : xbad ∉ range φ := by
  rintro ⟨t, ht⟩
  have hc : ∀ n, ∃ m : ℤ, t / 2 ^ n - 2 * π * a n = m * (2 * π) := by
    intro n
    have h := congrArg (fun y : Sol ↦ (y : ℕ → Circle) n) ht
    simp only [φ, xbad] at h
    apply Circle.exp_eq_one.mp
    rw [Circle.exp_sub, h, div_self']
  have hπ : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨T, hT⟩ := hc 0
  simp only [pow_zero, div_one, a, one_pow, sub_self, zero_div, mul_zero, sub_zero] at hT
  have hdvd : ∀ n : ℕ, (2 ^ n : ℤ) ∣ 3 * T + 1 := by
    intro n
    obtain ⟨m, hm⟩ := hc n
    refine ⟨2 ^ n + 3 * m, ?_⟩
    rw [hT] at hm
    unfold a at hm
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : (3 * T + 1 : ℝ) = 2 ^ n * (2 ^ n + 3 * m) := by
      field_simp at hm
      nlinarith [hm, hπ]
    exact_mod_cast this
  have hz : 3 * T + 1 = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd (3 * T + 1).natAbs)
    rw [Int.natAbs_pow]
    simpa using Nat.lt_two_pow_self
  omega

lemma not_pathConnectedSpace_Sol : ¬ PathConnectedSpace Sol := by
  intro hpc
  obtain γ := (PathConnectedSpace.joined (1 : Sol) xbad).somePath
  have cov := Circle.isCoveringMap_exp
  let c : ℕ → C(unitInterval, Circle) := fun n ↦
    ⟨fun s ↦ (γ s : ℕ → Circle) n, (continuous_apply n).comp (continuous_subtype_val.comp
      γ.continuous)⟩
  have c0 : ∀ n, c n 0 = Circle.exp 0 := fun n ↦ by
    simp only [c, ContinuousMap.coe_mk, γ.source, Circle.exp_zero]
    rfl
  obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts (c 0) 0 (c0 0)
  have key : ∀ n s, Circle.exp (Γ s / 2 ^ n) = c n s := by
    intro n
    induction n with
    | zero =>
      intro s
      simpa using congrFun hΓ s
    | succ n ih =>
      obtain ⟨Γ', hΓ', hΓ'0⟩ := cov.exists_path_lifts (c (n + 1)) 0 (c0 (n + 1))
      have h2 : (Circle.exp ∘ fun s ↦ 2 * Γ' s) = (Circle.exp ∘ fun s ↦ Γ s / 2 ^ n) := by
        funext s
        simp only [Function.comp]
        rw [ih s, show (2 * Γ' s : ℝ) = ((2 : ℕ) : ℝ) * Γ' s by norm_num, Circle.exp_natCast_mul]
        have := congrFun hΓ' s
        simp only [Function.comp] at this
        rw [this]
        exact (γ s).2 n
      have heq := cov.eq_of_comp_eq (continuous_const.mul Γ'.continuous)
        (Γ.continuous.div_const _) h2 0 (by simp [hΓ'0, hΓ0])
      intro s
      have hs := congrFun heq s
      have hΓ's : Γ' s = Γ s / 2 ^ (n + 1) := by
        rw [Pi.mul_apply, eq_div_iff (by positivity)] at hs
        rw [pow_succ]
        field_simp
        linarith
      rw [← hΓ's]
      have := congrFun hΓ' s
      simpa using this
  apply xbad_notMem
  refine ⟨Γ 1, Subtype.ext (funext fun n ↦ ?_)⟩
  change Circle.exp (Γ 1 / 2 ^ n) = (xbad : ℕ → Circle) n
  rw [key n 1]
  change (γ 1 : ℕ → Circle) n = _
  rw [γ.target]

/-- Scottish Book Problem 160 (2), negative: the dyadic solenoid `Sol`, with any metric inducing its
topology, is a connected metric group that is not path connected. -/
theorem scottish_book_160_parts_ii :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G],
      ConnectedSpace G → PathConnectedSpace G := by
  intro h
  have : TopologicalSpace.MetrizableSpace Sol := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let m : MetricSpace Sol := TopologicalSpace.metrizableSpaceMetric Sol
  exact not_pathConnectedSpace_Sol (@h Sol _ m (inferInstanceAs (IsTopologicalGroup Sol))
    connectedSpace_Sol)

end Funktor.ScottishBook160Solenoid
