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
import Funktor.Goose.Obstruction

/-!
# Countable index types and complex data (steps O6 and R1 of `Funktor/Goose/PLAN.md`)

* `not_mazur_of_obstruction_countable` (O6): the obstruction lemma for real data indexed by any
  countable types, with decay along the cofinite filters.
* `not_mazur_of_complex_obstruction` (R1): the same for complex data, through the realification
  `z ↦ [[Re z, -Im z], [Im z, Re z]]` on the index types `ι × Fin 2`, `κ × Fin 2`. Davie's
  construction is complex (characters of `ZMod 3`), Mazur's question is real.
-/

namespace Funktor.Goose

open Filter Topology unitInterval Function

noncomputable section

/-! ### O6: transport to `ℕ` -/

/-- Extension by zero of a matrix along injections into `ℕ`. -/
def extMat {ι κ : Type*} (fι : ι → ℕ) (fκ : κ → ℕ) (M : ι → κ → ℝ) : ℕ → ℕ → ℝ :=
  extend fι (fun a ↦ extend fκ (M a) 0) 0

lemma extMat_apply {ι κ : Type*} {fι : ι → ℕ} {fκ : κ → ℕ} (hι : Injective fι)
    (hκ : Injective fκ) (M : ι → κ → ℝ) (a : ι) (b : κ) :
    extMat fι fκ M (fι a) (fκ b) = M a b := by
  simp [extMat, hι.extend_apply, hκ.extend_apply]

lemma extMat_left {ι κ : Type*} {fι : ι → ℕ} {fκ : κ → ℕ} (M : ι → κ → ℝ) {n : ℕ}
    (hn : ¬ ∃ a, fι a = n) (m : ℕ) : extMat fι fκ M n m = 0 := by
  simp [extMat, extend_apply' _ _ _ hn]

lemma extMat_right {ι κ : Type*} {fι : ι → ℕ} {fκ : κ → ℕ} (hι : Injective fι)
    (M : ι → κ → ℝ) (n : ℕ) {m : ℕ} (hm : ¬ ∃ b, fκ b = m) : extMat fι fκ M n m = 0 := by
  by_cases hn : ∃ a, fι a = n
  · obtain ⟨a, rfl⟩ := hn
    simp [extMat, hι.extend_apply, extend_apply' _ _ _ hm]
  · exact extMat_left M hn m

lemma abs_extMat_le {ι κ : Type*} {fι : ι → ℕ} {fκ : κ → ℕ} (hι : Injective fι)
    (hκ : Injective fκ) (M : ι → κ → ℝ) (n m : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b, fι a = n → fκ b = m → |M a b| ≤ ε) : |extMat fι fκ M n m| ≤ ε := by
  by_cases hn : ∃ a, fι a = n
  · by_cases hm : ∃ b, fκ b = m
    · obtain ⟨a, rfl⟩ := hn
      obtain ⟨b, rfl⟩ := hm
      rw [extMat_apply hι hκ]; exact h a b rfl rfl
    · rw [extMat_right hι M n hm, abs_zero]; exact hε
  · rw [extMat_left M hn m, abs_zero]; exact hε

/-- From cofinite decay to decay along `ℕ`. -/
lemma decay_nat {ι : Type*} (fι : ι → ℕ) (P : ι → Prop) (hP : ∀ᶠ i in cofinite, P i) :
    ∃ N, ∀ a, N ≤ fι a → P a := by
  rw [eventually_cofinite] at hP
  obtain ⟨N0, hN0⟩ := (hP.image fι).bddAbove
  refine ⟨N0 + 1, fun a ha ↦ ?_⟩
  by_contra hPa
  have := hN0 ⟨a, hPa, rfl⟩
  omega

/-- **O6.** The obstruction lemma for real data on countable index types. -/
theorem not_mazur_of_obstruction_countable {ι κ : Type*} [Countable ι] [Countable κ]
    (M W : ι → κ → ℝ) (hB : ∃ B, ∀ i j, |M i j| ≤ B)
    (hrow : ∀ ε > 0, ∀ᶠ i in cofinite, ∀ j, |M i j| ≤ ε)
    (hcol : ∀ ε > 0, ∀ᶠ j in cofinite, ∀ i, |M i j| ≤ ε)
    (hW : Summable fun p : ι × κ ↦ |W p.1 p.2|)
    (hZ : ∀ a b, ∑' p : ι × κ, W p.1 p.2 * M a p.2 * M p.1 b = 0)
    (hT : ∑' p : ι × κ, W p.1 p.2 * M p.1 p.2 ≠ 0) :
    ¬ ∀ f : I → I → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
      ∃ (n : ℕ) (a b : Fin n → I) (c : Fin n → ℝ),
        ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε := by
  obtain ⟨fι, hι⟩ := Countable.exists_injective_nat ι
  obtain ⟨fκ, hκ⟩ := Countable.exists_injective_nat κ
  obtain ⟨B, hB⟩ := hB
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  set M' := extMat fι fκ M
  set W' := extMat fι fκ W
  have hg : Injective (Prod.map fι fκ) := hι.prodMap hκ
  -- sums over `ℕ × ℕ` of functions supported on the image
  have hsupp : ∀ F : ℕ × ℕ → ℝ, (∀ p, F p ≠ 0 → W' p.1 p.2 ≠ 0) →
      ∑' p : ℕ × ℕ, F p = ∑' q : ι × κ, F (fι q.1, fκ q.2) := by
    intro F hF
    refine (hg.tsum_eq fun p hp ↦ ?_).symm
    have h1 := hF p hp
    by_cases hn : ∃ a, fι a = p.1
    · by_cases hm : ∃ b, fκ b = p.2
      · obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm
        exact ⟨(a, b), Prod.ext ha hb⟩
      · exact absurd (extMat_right hι W p.1 hm) h1
    · exact absurd (extMat_left W hn p.2) h1
  refine not_mazur_of_obstruction M' W' ⟨max B 0, fun i j ↦ abs_extMat_le hι hκ M i j hB0
      fun a b _ _ ↦ (hB a b).trans (le_max_left _ _)⟩ ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    obtain ⟨N, hN⟩ := decay_nat fι _ (hrow ε hε)
    exact ⟨N, fun i hi j ↦ abs_extMat_le hι hκ M i j hε.le fun a b ha _ ↦ hN a (ha ▸ hi) b⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := decay_nat fκ _ (hcol ε hε)
    exact ⟨N, fun j hj i ↦ abs_extMat_le hι hκ M i j hε.le fun a b _ hb ↦ hN b (hb ▸ hj) a⟩
  · have : (fun p : ℕ × ℕ ↦ |W' p.1 p.2|) ∘ Prod.map fι fκ = fun q : ι × κ ↦ |W q.1 q.2| := by
      funext q; simp [W', extMat_apply hι hκ]
    rw [← hg.summable_iff, this]
    · exact hW
    · intro p hp
      by_cases hn : ∃ a, fι a = p.1
      · by_cases hm : ∃ b, fκ b = p.2
        · obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm
          exact absurd ⟨(a, b), Prod.ext ha hb⟩ hp
        · simp [W', extMat_right hι W p.1 hm]
      · simp [W', extMat_left W hn p.2]
  · intro a' b'
    rw [hsupp _ fun p hp h ↦ hp (by rw [h]; ring)]
    by_cases ha : ∃ a, fι a = a'
    · by_cases hb : ∃ b, fκ b = b'
      · obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
        simp only [M', W', extMat_apply hι hκ]
        exact hZ a b
      · simp [M', extMat_right hι M _ hb]
    · simp [M', extMat_left M ha]
  · rw [hsupp _ fun p hp h ↦ hp (by rw [h]; ring)]
    simp only [M', W', extMat_apply hι hκ]
    exact hT
/-! ### R1: realification -/

/-- The real `2 × 2` matrix `[[Re z, -Im z], [Im z, Re z]]` of a complex number. -/
def rmat (z : ℂ) (r q : Fin 2) : ℝ := ![![z.re, -z.im], ![z.im, z.re]] r q

lemma rmat_zero (r q : Fin 2) : rmat 0 r q = 0 := by
  fin_cases r <;> fin_cases q <;> simp [rmat]

lemma abs_rmat_le (z : ℂ) (r q : Fin 2) : |rmat z r q| ≤ ‖z‖ := by
  fin_cases r <;> fin_cases q <;>
    simp [rmat, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma rmat_mul3 (x y z : ℂ) (r q : Fin 2) :
    ∑ s, ∑ t, rmat ((starRingEnd ℂ) y) s t * rmat x r t * rmat z s q = rmat (x * y * z) r q := by
  fin_cases r <;> fin_cases q <;>
    simp [rmat, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

lemma rmat_trace (w m : ℂ) :
    ∑ s, ∑ t, rmat ((starRingEnd ℂ) w) s t * rmat m s t = 2 * (w * m).re := by
  simp [rmat, Fin.sum_univ_two, Complex.mul_re]; ring

lemma rmat_tsum {α : Type*} {f : α → ℂ} (hf : Summable f) (r q : Fin 2) :
    ∑' a, rmat (f a) r q = rmat (∑' a, f a) r q := by
  fin_cases r <;> fin_cases q <;>
    simp [rmat, Complex.re_tsum hf, Complex.im_tsum hf, tsum_neg]

lemma summable_double {ι κ : Type*} (X : (ι × Fin 2) × (κ × Fin 2) → ℝ) (g : ι × κ → ℝ)
    (hg : Summable g) (hX : ∀ i s j t, |X ((i, s), (j, t))| ≤ g (i, j)) : Summable X := by
  set e := Equiv.prodProdProdComm ι κ (Fin 2) (Fin 2)
  rw [← e.summable_iff]
  have hg0 : ∀ q, 0 ≤ g q := fun q ↦ (abs_nonneg _).trans (hX q.1 0 q.2 0)
  have hG : Summable fun r : (ι × κ) × (Fin 2 × Fin 2) ↦ g r.1 := by
    rw [summable_prod_of_nonneg (fun r ↦ hg0 r.1)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hg.mul_left _
  exact Summable.of_norm_bounded hG fun r ↦ by
    rw [Real.norm_eq_abs]; exact hX r.1.1 r.2.1 r.1.2 r.2.2

lemma tsum_double {ι κ : Type*} (X : (ι × Fin 2) × (κ × Fin 2) → ℝ) (hX : Summable X) :
    ∑' p, X p = ∑' q : ι × κ, ∑ s, ∑ t, X ((q.1, s), (q.2, t)) := by
  set e := Equiv.prodProdProdComm ι κ (Fin 2) (Fin 2)
  have hs : Summable fun c ↦ X (e c) := e.summable_iff.2 hX
  rw [← e.tsum_eq, hs.tsum_prod]
  refine tsum_congr fun q ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  rfl

/-- **R1.** The obstruction lemma for complex data on countable index types. -/
theorem not_mazur_of_complex_obstruction {ι κ : Type*} [Countable ι] [Countable κ]
    (M W : ι → κ → ℂ) (hB : ∃ B, ∀ i j, ‖M i j‖ ≤ B)
    (hrow : ∀ ε > 0, ∀ᶠ i in cofinite, ∀ j, ‖M i j‖ ≤ ε)
    (hcol : ∀ ε > 0, ∀ᶠ j in cofinite, ∀ i, ‖M i j‖ ≤ ε)
    (hW : Summable fun p : ι × κ ↦ ‖W p.1 p.2‖)
    (hZ : ∀ a b, ∑' p : ι × κ, W p.1 p.2 * M a p.2 * M p.1 b = 0)
    (hT : (∑' p : ι × κ, W p.1 p.2 * M p.1 p.2).re ≠ 0) :
    ¬ ∀ f : I → I → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
      ∃ (n : ℕ) (a b : Fin n → I) (c : Fin n → ℝ),
        ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε := by
  obtain ⟨B, hB⟩ := hB
  have hRM : ∀ (i : ι × Fin 2) (j : κ × Fin 2), |rmat (M i.1 j.1) i.2 j.2| ≤ B :=
    fun i j ↦ (abs_rmat_le _ _ _).trans (hB _ _)
  have hRW : ∀ (i : ι × Fin 2) (j : κ × Fin 2),
      |rmat ((starRingEnd ℂ) (W i.1 j.1)) i.2 j.2| ≤ ‖W i.1 j.1‖ :=
    fun i j ↦ (abs_rmat_le _ _ _).trans (by rw [Complex.norm_conj])
  have hprod : ∀ a b, Summable fun q : ι × κ ↦ M a q.2 * W q.1 q.2 * M q.1 b := by
    intro a b
    refine Summable.of_norm_bounded (hW.mul_right (B * B)) fun q ↦ ?_
    rw [norm_mul, norm_mul]
    have := hB a q.2; have := hB q.1 b
    have := norm_nonneg (M a q.2); have := norm_nonneg (W q.1 q.2); have := norm_nonneg (M q.1 b)
    have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB a q.2)
    calc ‖M a q.2‖ * ‖W q.1 q.2‖ * ‖M q.1 b‖ ≤ B * ‖W q.1 q.2‖ * B := by gcongr
      _ = ‖W q.1 q.2‖ * (B * B) := by ring
  have hdouble : ∀ (F : (ι × Fin 2) × (κ × Fin 2) → ℝ) (C : ℝ),
      (∀ i s j t, |F ((i, s), (j, t))| ≤ ‖W i j‖ * C) → Summable F :=
    fun F C hF ↦ summable_double F (fun q ↦ ‖W q.1 q.2‖ * C) (hW.mul_right C) hF
  refine not_mazur_of_obstruction_countable
    (fun (i : ι × Fin 2) (j : κ × Fin 2) ↦ rmat (M i.1 j.1) i.2 j.2)
    (fun (i : ι × Fin 2) (j : κ × Fin 2) ↦ rmat ((starRingEnd ℂ) (W i.1 j.1)) i.2 j.2)
    ⟨B, hRM⟩ ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    have h := hrow ε hε
    rw [eventually_cofinite] at h ⊢
    refine (h.prod (Set.finite_univ (α := Fin 2))).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨fun h' ↦ absurd (h' j.1) (not_le.2 (hj.trans_le (abs_rmat_le _ _ _))), trivial⟩
  · intro ε hε
    have h := hcol ε hε
    rw [eventually_cofinite] at h ⊢
    refine (h.prod (Set.finite_univ (α := Fin 2))).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hj
    obtain ⟨i, hi⟩ := hj
    exact ⟨fun h' ↦ absurd (h' i.1) (not_le.2 (hi.trans_le (abs_rmat_le _ _ _))), trivial⟩
  · exact hdouble _ 1 fun i s j t ↦ by
      rw [abs_abs, mul_one]; exact hRW (i, s) (j, t)
  · intro a b
    have hs : Summable fun p : (ι × Fin 2) × (κ × Fin 2) ↦
        rmat ((starRingEnd ℂ) (W p.1.1 p.2.1)) p.1.2 p.2.2 * rmat (M a.1 p.2.1) a.2 p.2.2 *
          rmat (M p.1.1 b.1) p.1.2 b.2 := by
      refine hdouble _ (B * B) fun i s j t ↦ ?_
      rw [abs_mul, abs_mul]
      have h1 := hRW (i, s) (j, t); have h2 := hRM a (j, t); have h3 := hRM (i, s) b
      have := abs_nonneg (rmat ((starRingEnd ℂ) (W i j)) s t)
      have := abs_nonneg (rmat (M a.1 j) a.2 t)
      have := abs_nonneg (rmat (M i b.1) s b.2)
      have hBnn : 0 ≤ B := (abs_nonneg _).trans h2
      calc |rmat ((starRingEnd ℂ) (W i j)) s t| * |rmat (M a.1 j) a.2 t| * |rmat (M i b.1) s b.2|
          ≤ ‖W i j‖ * B * B := by gcongr
        _ = ‖W i j‖ * (B * B) := by ring
    rw [tsum_double _ hs]
    simp only [rmat_mul3]
    rw [rmat_tsum (hprod a.1 b.1)]
    have : ∑' q : ι × κ, M a.1 q.2 * W q.1 q.2 * M q.1 b.1 = 0 := by
      rw [← hZ a.1 b.1]; exact tsum_congr fun q ↦ by ring
    rw [this, rmat_zero]
  · have hs : Summable fun p : (ι × Fin 2) × (κ × Fin 2) ↦
        rmat ((starRingEnd ℂ) (W p.1.1 p.2.1)) p.1.2 p.2.2 * rmat (M p.1.1 p.2.1) p.1.2 p.2.2 := by
      refine hdouble _ B fun i s j t ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (hRW (i, s) (j, t)) (hRM (i, s) (j, t)) (abs_nonneg _) (norm_nonneg _)
    rw [tsum_double _ hs]
    simp only [rmat_trace]
    have hs' : Summable fun q : ι × κ ↦ W q.1 q.2 * M q.1 q.2 :=
      Summable.of_norm_bounded (hW.mul_right B) fun q ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _)
    rw [tsum_mul_left, ← Complex.re_tsum hs']
    exact mul_ne_zero two_ne_zero hT

end

end Funktor.Goose
