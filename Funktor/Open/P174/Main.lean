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
import FormalConjectures.ScottishBook.«174»

/-!
# Scottish Book Problem 174: the Neumann series may diverge in a Fréchet space

On `ℕ → ℝ × ℝ` let `U` act on the `n`-th coordinate as `n • J`, where `J (a, b) = (-b, a)`.
Then `(1 - c n J)⁻¹ = (1 + c n J) / (1 + c² n²)` on every coordinate, so `x - c • U x` is a
continuous linear equivalence for every `c`. For `c ≠ 0` and `x = (1, 0)` on every coordinate,
the `n`-th coordinate of `c ^ k • U ^ k x` has `a² + b² = (c n) ^ (2 k) ≥ 1` once `|c n| ≥ 1`, so
the terms do not tend to zero and the partial sums do not converge.
-/

namespace Funktor.Open.P174

open ScottishBook174 Filter Topology

/-- The rotation by a right angle. -/
noncomputable def J : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem J_apply (p : ℝ × ℝ) : J p = (-p.2, p.1) := rfl

/-- The operator `U`. -/
noncomputable def U : SeqSpace →L[ℝ] SeqSpace :=
  ContinuousLinearMap.pi fun n ↦ (n : ℝ) • (J.comp (ContinuousLinearMap.proj n))

theorem U_apply (x : SeqSpace) (n : ℕ) : U x n = (n : ℝ) • J (x n) := rfl

/-- The inverse of `x ↦ x - c • U x`. -/
noncomputable def V (c : ℝ) : SeqSpace →L[ℝ] SeqSpace :=
  ContinuousLinearMap.pi fun n ↦
    ((1 + (c * n) ^ 2)⁻¹ : ℝ) • ((ContinuousLinearMap.id ℝ (ℝ × ℝ) + (c * n) • J).comp
      (ContinuousLinearMap.proj n))

theorem V_apply (c : ℝ) (x : SeqSpace) (n : ℕ) :
    V c x n = ((1 + (c * n) ^ 2)⁻¹ : ℝ) • (x n + (c * n) • J (x n)) := rfl

/-- `a² + b²`. -/
def φ (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

theorem φ_J (p : ℝ × ℝ) : φ (J p) = φ p := by
  simp only [φ, J_apply]
  ring

theorem φ_J_pow (k : ℕ) (p : ℝ × ℝ) : φ ((J ^ k) p) = φ p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change φ (J ((J ^ k) p)) = φ p
    rw [φ_J, ih]

theorem φ_smul (t : ℝ) (p : ℝ × ℝ) : φ (t • p) = t ^ 2 * φ p := by
  simp only [φ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem continuous_φ : Continuous φ := by
  unfold φ
  fun_prop

theorem U_pow_apply (k : ℕ) (x : SeqSpace) (n : ℕ) :
    (U ^ k) x n = ((n : ℝ) ^ k) • (J ^ k) (x n) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change (U ^ k) (U x) n = _
    rw [ih, U_apply, map_smul, smul_smul, pow_succ J, pow_succ]
    rfl

theorem main : type_of% scottish_book_174 := by
  refine ⟨U, fun c ↦ ?_, fun c hc ↦ ?_⟩
  · have hden : ∀ n : ℕ, (1 + (c * n) ^ 2 : ℝ) ≠ 0 := fun n ↦ by positivity
    refine ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℝ SeqSpace - c • U) (V c)
      ?_ ?_, fun x ↦ rfl⟩
    · intro x
      funext n
      have h := hden n
      rw [V_apply]
      have e : ((ContinuousLinearMap.id ℝ SeqSpace - c • U) x) n =
          x n - c • ((n : ℝ) • J (x n)) := rfl
      rw [e]
      ext
      · simp [J_apply]
        field_simp
        ring
      · simp [J_apply]
        field_simp
        ring
    · intro x
      funext n
      have h := hden n
      have e : ((ContinuousLinearMap.id ℝ SeqSpace - c • U) (V c x)) n =
          V c x n - c • ((n : ℝ) • J (V c x n)) := rfl
      rw [e, V_apply]
      ext
      · simp [J_apply]
        field_simp
        ring
      · simp [J_apply]
        field_simp
        ring
  · refine ⟨fun _ ↦ (1, 0), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / |c|)
    have hcn : 1 ≤ |c * n| := by
      rw [abs_mul, Nat.abs_cast]
      rw [div_le_iff₀ (abs_pos.mpr hc)] at hn
      linarith
    -- the `n`-th coordinates of the terms tend to zero
    have hS : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, c ^ k • (U ^ k) fun _ ↦ ((1 : ℝ), (0 : ℝ))) n) atTop (𝓝 (y n)) :=
      ((continuous_apply n).tendsto y).comp hy
    have hterm : Tendsto (fun N : ℕ ↦ (c ^ N • (U ^ N) fun _ ↦ ((1 : ℝ), (0 : ℝ))) n) atTop
        (𝓝 0) := by
      have h2 := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
      rw [sub_self] at h2
      refine h2.congr fun N ↦ ?_
      simp only [Function.comp_apply, Finset.sum_range_succ, Pi.add_apply, add_sub_cancel_left]
    have hlim := (continuous_φ.tendsto 0).comp hterm
    have hval : ∀ k : ℕ,
        φ ((c ^ k • (U ^ k) fun _ ↦ ((1 : ℝ), (0 : ℝ))) n) = ((c * n) ^ 2) ^ k := by
      intro k
      rw [Pi.smul_apply, U_pow_apply, smul_smul, φ_smul, φ_J_pow]
      simp only [φ]
      ring
    have h1 : ∀ k : ℕ, 1 ≤ φ ((c ^ k • (U ^ k) fun _ ↦ ((1 : ℝ), (0 : ℝ))) n) := by
      intro k
      rw [hval]
      have : (1 : ℝ) ≤ (c * n) ^ 2 := by
        have := sq_abs (c * n)
        nlinarith [abs_nonneg (c * n)]
      exact one_le_pow₀ this
    have h0 : φ (0 : ℝ × ℝ) = 0 := by simp [φ]
    rw [h0] at hlim
    have hev := hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨k, hk⟩ := hev.exists
    exact absurd (h1 k) (not_le.mpr hk)

end Funktor.Open.P174

#print axioms Funktor.Open.P174.main
