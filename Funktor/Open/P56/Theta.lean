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
import Funktor.Open.P56.Strong

/-!
# Scottish Book Problem 56: the choice of the perturbation direction

* `exists_direction`: if `G` is a functional of degree `m` which is not identically zero, then
  there is a direction `θ` such that every line `y + ℕ • θ` contains a point where `G ≠ 0`.
  (Take the largest order `e` of a nonvanishing mixed difference; by Fréchet–Djoković some
  difference `Δ_θ^e G` is nonzero, and it does not depend on the base point.)
* `gFun`: the value of the polynomial without perturbation,
  `gFun F v r m z ν δ = ∑_j B_j(ν) ∑_i B_i(r ν + δ) latD F v (-(r • v)) i j z`.
* `exists_theta_dependence`: if `gFun … z ν δ` depends on `ν` for some `z`, then there are a
  direction `θ` and line polynomials `Q` such that `psiPoly (Q y) r m` depends on the variable
  `n` for every `y`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isOfDegree_sum_mul [AddCommGroup E] [Module ℝ E] {ι : Type} (S : Finset ι)
    (w : ι → ℝ) (G : ι → E → ℝ) {m : ℕ} (hG : ∀ i ∈ S, IsOfDegree (G i) m) :
    IsOfDegree (fun x ↦ ∑ i ∈ S, w i * G i x) m := by
  intro x h
  choose! c hc using fun i (hi : i ∈ S) ↦ hG i hi x h
  refine ⟨fun j ↦ ∑ i ∈ S, w i * c i j, fun t ↦ ?_⟩
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hc i hi t, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

omit [NormedSpace ℝ E] in
/-- If all mixed differences of order `e + 1` vanish, the mixed differences of order `e` do not
depend on the base point. -/
theorem AS_const {G : E → ℝ} {e : ℕ} (hvan : ∀ (h : ℕ → E) (x : E), mixedDiff (e + 1) h G x = 0)
    (h : ℕ → E) (x y : E) : mixedDiff e h G x = mixedDiff e h G y := by
  have key : ∀ x z : E, mixedDiff e h G (x + z) = mixedDiff e h G x := by
    intro x z
    have h1 := hvan (extTuple e h z) x
    rw [mixedDiff_succ] at h1
    have h2 : extTuple e h z e = z := by simp [extTuple]
    have h3 : ∀ w, mixedDiff e (extTuple e h z) G w = mixedDiff e h G w := fun w ↦
      AS_congr (fun t ht ↦ by simp [extTuple, ht]) G w
    rw [h2, h3, h3] at h1
    linarith
  have := key x (y - x)
  rw [add_sub_cancel] at this
  exact this.symm

/-- The pure difference as a mixed difference with equal increments. -/
theorem pure_eq_AS (G : E → ℝ) (e : ℕ) (x k : E) :
    ∑ j ∈ range (e + 1), ((-1 : ℝ) ^ (e - j) * (e.choose j : ℝ)) * G (x + (j : ℝ) • k) =
      mixedDiff e (fun _ ↦ k) G x := by
  have h1 := fwdDiff_iter_AS 0 (fun _ ↦ k) k G e x
  have e0 : mixedDiff 0 (fun _ ↦ k) G = G := funext fun z ↦ mixedDiff_zero _ G z
  rw [zero_add, e0] at h1
  have h2 : mixedDiff e (extTuple 0 (fun _ ↦ k) k) G x = mixedDiff e (fun _ ↦ k) G x :=
    AS_congr (fun t _ ↦ by simp [extTuple]) G x
  rw [← h2, ← h1, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [zsmul_eq_mul, Nat.cast_smul_eq_nsmul]

theorem exists_direction {G : E → ℝ} {m : ℕ} (hG : IsOfDegree G m) (hne : ∃ z, G z ≠ 0) :
    ∃ θ : E, ∀ y : E, ∃ j : ℕ, G (y + (j : ℝ) • θ) ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := hne
  have hex : ∃ e : ℕ, ∀ (h : ℕ → E) (x : E), mixedDiff (e + 1) h G x = 0 :=
    ⟨m, fun h x ↦ AS_degree hG h x⟩
  obtain ⟨e, he⟩ : ∃ e, e = Nat.find hex := ⟨_, rfl⟩
  have hvan : ∀ (h : ℕ → E) (x : E), mixedDiff (e + 1) h G x = 0 := he ▸ Nat.find_spec hex
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · -- `G` is constant
    refine ⟨0, fun y ↦ ⟨0, ?_⟩⟩
    rw [h0] at hvan
    have h1 := AS_const (e := 0) hvan (fun _ ↦ (0 : E)) (y + ((0 : ℕ) : ℝ) • (0 : E)) z
    rw [mixedDiff_zero, mixedDiff_zero] at h1
    rw [h1]
    exact hz
  · -- some mixed difference of order `e` does not vanish
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hnot : ¬ ∀ (h : ℕ → E) (x : E), mixedDiff (e' + 1) h G x = 0 :=
      Nat.find_min hex (by rw [← he]; exact Nat.lt_succ_self e')
    have hpure : ¬ ∀ x k : E, mixedDiff (e' + 1) (fun _ ↦ k) G x = 0 := by
      intro hall
      apply hnot
      intro h x
      exact mixedDiff_eq_zero_of_pure (fun x k ↦ by rw [pure_eq_AS]; exact hall x k) h x
    push Not at hpure
    obtain ⟨x', k, hk⟩ := hpure
    refine ⟨k, fun y ↦ ?_⟩
    have hy : mixedDiff (e' + 1) (fun _ ↦ k) G y ≠ 0 := by
      rw [AS_const hvan (fun _ ↦ k) y x']
      exact hk
    by_contra hall
    push Not at hall
    apply hy
    unfold mixedDiff
    refine sum_eq_zero fun S _ ↦ ?_
    rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hall S.card, mul_zero]

/-- The value of the unperturbed polynomial at the base point `z`. -/
noncomputable def gFun (F : E → ℝ) (v : E) (r : ℝ) (m : ℕ) (z : E) (ν δ : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), (binomPoly j).eval ν *
    ∑ i ∈ range (m + 1), (binomPoly i).eval (r * ν + δ) * latD F v (-(r • v)) i j z

theorem eval_indep (p : MvPolynomial (Fin 3) ℝ) (h : ∀ μ ∈ p.support, μ 0 = 0)
    (ν ν' δ s : ℝ) :
    MvPolynomial.eval ![ν, δ, s] p = MvPolynomial.eval ![ν', δ, s] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine sum_congr rfl fun μ hμ ↦ ?_
  rw [Fin.prod_univ_three, Fin.prod_univ_three, h μ hμ]
  simp

theorem exists_theta_dependence {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v : E) (r : ℝ)
    (hdep : ∃ (z : E) (ν ν' δ : ℝ), gFun F v r m z ν δ ≠ gFun F v r m z ν' δ) :
    ∃ (θ : E) (Q : E → ℕ → ℕ → Polynomial ℝ),
      (∀ y i j, ∀ t : ℚ, (Q y i j).eval (t : ℝ) = latD F v (-(r • v)) i j (y + (t : ℝ) • θ)) ∧
        ∀ y, ∃ μ ∈ (psiPoly (Q y) r m).support, μ 0 ≠ 0 := by
  obtain ⟨z, ν, ν', δ, hz⟩ := hdep
  -- the difference `c z = gFun z ν δ - gFun z ν' δ` is a functional of degree `m`
  have hc : IsOfDegree (fun x ↦ gFun F v r m x ν δ - gFun F v r m x ν' δ) m := by
    have h1 := isOfDegree_sum_mul ((range (m + 1)) ×ˢ (range (m + 1)))
      (fun q : ℕ × ℕ ↦ (binomPoly q.1).eval ν * (binomPoly q.2).eval (r * ν + δ) -
        (binomPoly q.1).eval ν' * (binomPoly q.2).eval (r * ν' + δ))
      (fun q : ℕ × ℕ ↦ latD F v (-(r • v)) q.2 q.1) (m := m)
      (fun q _ ↦ isOfDegree_latD hF v (-(r • v)) q.2 q.1)
    have e : (fun x ↦ gFun F v r m x ν δ - gFun F v r m x ν' δ) =
        fun x ↦ ∑ q ∈ (range (m + 1)) ×ˢ (range (m + 1)),
          ((binomPoly q.1).eval ν * (binomPoly q.2).eval (r * ν + δ) -
            (binomPoly q.1).eval ν' * (binomPoly q.2).eval (r * ν' + δ)) *
              latD F v (-(r • v)) q.2 q.1 x := by
      funext x
      unfold gFun
      rw [sum_product]
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
      ring
    rw [e]
    exact h1
  obtain ⟨θ, hθ⟩ := exists_direction hc ⟨z, sub_ne_zero.mpr hz⟩
  choose Q hQ using fun (y : E) (i j : ℕ) ↦
    exists_linePoly (isOfDegree_latD hF v (-(r • v)) i j) y θ
  refine ⟨θ, Q, hQ, fun y ↦ ?_⟩
  obtain ⟨j, hj⟩ := hθ y
  by_contra hall
  push Not at hall
  apply hj
  have h1 := eval_indep (psiPoly (Q y) r m) hall ν ν' δ ((j : ℚ) : ℝ)
  rw [eval_psiPoly_general, eval_psiPoly_general] at h1
  simp only [hQ] at h1
  unfold gFun
  rw [sub_eq_zero]
  have e : ((j : ℚ) : ℝ) = (j : ℝ) := by push_cast; rfl
  rw [e] at h1
  exact h1

/-- If the unperturbed polynomial depends on `ν` at some base point, for some vector `v` and some
irrational `r > 0`, then `F` has a blow-up sequence. -/
theorem strong_of_gFun {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v : E) {r : ℝ}
    (hr : Irrational r) (hr0 : 0 < r)
    (hdep : ∃ (z : E) (ν ν' δ : ℝ), gFun F v r m z ν δ ≠ gFun F v r m z ν' δ) :
    HasBlowUpSequence F := by
  obtain ⟨θ, Q, hQ, hall⟩ := exists_theta_dependence hF v r hdep
  exact strong_of_dependence hF v θ hr hr0 Q hQ hall

end Funktor.Open.P56

#print axioms Funktor.Open.P56.strong_of_gFun
