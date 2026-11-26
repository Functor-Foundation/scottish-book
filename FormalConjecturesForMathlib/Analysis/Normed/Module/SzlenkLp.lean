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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import FormalConjecturesForMathlib.Analysis.Normed.Module.Reflexive
public import FormalConjecturesForMathlib.Analysis.Normed.Module.Szlenk

/-!
# Lower bounds for Szlenk iterates of `ℓ²`-sums and `ℓ¹`-products

* `WeakDual.Szlenk.image_iterate_subset`: Szlenk iterates are carried forward by weak-*
  continuous maps between duals that do not decrease norm distances.
* `WeakDual.Szlenk.zero_mem_iterate_lp`: if the `k`-th summand of an `ℓ²`-sum has a functional of
  norm at least `1 / 2` in its `γ k`-th iterate, and the `γ k` lie cofinally above every
  `δ' < δ`, then `0` lies in the `δ`-th iterate of the dual ball of the sum (`ε < 1 / 2`): the
  functionals lifted to different summands are `1 / 2` apart and tend weak-* to `0`.
* `WeakDual.Szlenk.exists_mem_iterate_l1`: if `0` lies in the `a`-th iterate for `S`, the
  `ℓ¹`-product `S ⊕₁ ℝ` has a functional of norm at least `1 / 2` (in fact `1`) in its `a`-th
  iterate.

Together they give separable reflexive spaces with arbitrarily large countable Szlenk index
(`Funktor/ScottishBook49i.lean`).
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace WeakDual.Szlenk

open Set Metric NormedSpace

universe u

section Transport

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Szlenk iterates are carried forward by weak-* continuous maps that do not decrease norm
distances. -/
theorem image_iterate_subset {Φ : WeakDual ℝ X → WeakDual ℝ Y} (hΦ : Continuous Φ)
    (hexp : ∀ x y, ‖toStrongDual x - toStrongDual y‖ ≤
      ‖toStrongDual (Φ x) - toStrongDual (Φ y)‖)
    {ε : ℝ} {A : Set (WeakDual ℝ X)} {A' : Set (WeakDual ℝ Y)} (hA : Φ '' A ⊆ A')
    (a : Ordinal.{u}) : Φ '' iterate ε A a ⊆ iterate ε A' a := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa using hA
  | add_one a ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iterate_succ] at hx ⊢
    refine ⟨ih ⟨x, hx.1, rfl⟩, fun W hW => ?_⟩
    obtain ⟨y, hy, z, hz, hd⟩ := hx.2 (Φ ⁻¹' W) (hΦ.continuousAt.preimage_mem_nhds hW)
    exact ⟨Φ y, ⟨ih ⟨y, hy.1, rfl⟩, hy.2⟩, Φ z, ⟨ih ⟨z, hz.1, rfl⟩, hz.2⟩,
      hd.trans_le (hexp y z)⟩
  | limit a ha ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iterate_limit ha] at hx ⊢
    exact mem_iInter.2 fun b => ih b b.2 ⟨x, mem_iInter.1 hx b, rfl⟩

end Transport

section lp

open scoped ENNReal

variable {E : ℕ → Type u} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]

/-- The functional `y ∘ πₖ` on `ℓ²` induced by a functional on the `k`-th summand. -/
def lpLift (k : ℕ) (y : WeakDual ℝ (E k)) : WeakDual ℝ (lp E 2) :=
  StrongDual.toWeakDual ((toStrongDual y).comp (lpEval k))

/-- `lpLift k y` evaluates `y` at the `k`-th coordinate. -/
@[simp] theorem lpLift_apply (k : ℕ) (y : WeakDual ℝ (E k)) (f : lp E 2) :
    lpLift k y f = y (f k) := rfl

/-- `lpLift k` is weak-* continuous. -/
theorem continuous_lpLift (k : ℕ) : Continuous (lpLift (E := E) k) :=
  WeakDual.continuous_of_continuous_eval fun f => WeakDual.eval_continuous (f k)

/-- Against vectors supported in the `k`-th summand, `lpLift k y - lpLift j z` acts as `y` or
`y - z`; this gives the norm lower bounds below. -/
theorem norm_le_norm_lpLift_sub (k j : ℕ) (y : WeakDual ℝ (E k)) (z : WeakDual ℝ (E j))
    (w : StrongDual ℝ (E k)) (hw : ∀ x : E k, (toStrongDual (lpLift j z)) (lp.single 2 k x) =
      w x) :
    ‖toStrongDual y - w‖ ≤ ‖toStrongDual (lpLift k y) - toStrongDual (lpLift j z)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := (toStrongDual (lpLift k y) - toStrongDual (lpLift j z)).le_opNorm (lp.single 2 k x)
  rw [lp.norm_single (by norm_num)] at h
  convert h using 2
  simp only [sub_apply, hw]
  congr 1
  simp [lpLift]

/-- `lpLift k` does not decrease norm distances. -/
theorem norm_toStrongDual_lpLift_sub (k : ℕ) (y z : WeakDual ℝ (E k)) :
    ‖toStrongDual y - toStrongDual z‖ ≤
      ‖toStrongDual (lpLift k y) - toStrongDual (lpLift k z)‖ :=
  norm_le_norm_lpLift_sub k k y z (toStrongDual z) fun x => by simp [lpLift]

/-- Lifts from different summands are at distance at least the norm of the first. -/
theorem norm_toStrongDual_le_lpLift_sub {k j : ℕ} (hkj : k ≠ j) (y : WeakDual ℝ (E k))
    (z : WeakDual ℝ (E j)) :
    ‖toStrongDual y‖ ≤ ‖toStrongDual (lpLift k y) - toStrongDual (lpLift j z)‖ := by
  have := norm_le_norm_lpLift_sub k j y z 0 fun x => by
    simp [lpLift, Pi.single_eq_of_ne (Ne.symm hkj)]
  simpa using this

/-- `lpLift k` does not increase norms. -/
theorem norm_toStrongDual_lpLift_le (k : ℕ) (y : WeakDual ℝ (E k)) :
    ‖toStrongDual (lpLift k y)‖ ≤ ‖toStrongDual y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  calc ‖toStrongDual (lpLift k y) f‖ = ‖toStrongDual y (f k)‖ := rfl
    _ ≤ ‖toStrongDual y‖ * ‖f k‖ := (toStrongDual y).le_opNorm _
    _ ≤ ‖toStrongDual y‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) f k) (norm_nonneg _)

/-- Lifts of functionals of norm at most one from the successive summands tend weak-* to `0`. -/
theorem tendsto_lpLift {y : ∀ k, WeakDual ℝ (E k)} (hy : ∀ k, ‖toStrongDual (y k)‖ ≤ 1) :
    Tendsto (fun k => lpLift k (y k)) atTop (𝓝 0) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _
    (fun a b h => ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x)).2 fun f => ?_
  change Tendsto (fun k => (lpLift k (y k)) f) atTop (𝓝 0)
  have hf : Tendsto (fun k => ‖f k‖) atTop (𝓝 0) := by
    have hs : Summable fun k => ‖f k‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have h2 := hs.tendsto_atTop_zero
    have h3 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp h2
    refine (h3.congr fun k => ?_).trans (by simp)
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  refine squeeze_zero_norm (fun k => ?_) hf
  calc ‖(lpLift k (y k)) f‖ = ‖toStrongDual (y k) (f k)‖ := rfl
    _ ≤ ‖toStrongDual (y k)‖ * ‖f k‖ := (toStrongDual (y k)).le_opNorm _
    _ ≤ ‖f k‖ := mul_le_of_le_one_left (norm_nonneg _) (hy k)

/-- `lpLift k` maps Szlenk iterates of the dual ball of a summand into those of the sum. -/
theorem lpLift_iterate_subset (k : ℕ) {ε : ℝ} (a : Ordinal.{u}) :
    lpLift k '' iterate ε (dualBall (E k)) a ⊆ iterate ε (dualBall (lp E 2)) a := by
  have hball : lpLift k '' dualBall (E k) ⊆ dualBall (lp E 2) := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖toStrongDual y‖ ≤ 1 := by simpa using hy
    have h2 := (norm_toStrongDual_lpLift_le k y).trans h1
    simpa using h2
  exact image_iterate_subset (X := E k) (Y := lp E 2) (continuous_lpLift k)
    (norm_toStrongDual_lpLift_sub k) hball a

/-- **Szlenk iterates of an `ℓ²`-sum.** If each summand has a functional of norm at least `1 / 2`
in its `γ k`-th iterate and the `γ k` are cofinally above every `δ' < δ`, then `0` lies in the
`δ`-th iterate of the dual ball of the `ℓ²`-sum, for `ε < 1 / 2`. -/
theorem zero_mem_iterate_lp {ε : ℝ} (hε : ε < 1 / 2) (γ : ℕ → Ordinal.{u})
    (y : ∀ k, WeakDual ℝ (E k)) (hy : ∀ k, y k ∈ iterate ε (dualBall (E k)) (γ k))
    (hy' : ∀ k, 1 / 2 ≤ ‖toStrongDual (y k)‖) (δ : Ordinal.{u})
    (hδ : ∀ δ' < δ, ∀ m, ∃ k ≥ m, δ' ≤ γ k) :
    (0 : WeakDual ℝ (lp E 2)) ∈ iterate ε (dualBall (lp E 2)) δ := by
  have hz : ∀ k, ∀ a ≤ γ k, lpLift k (y k) ∈ iterate ε (dualBall (lp E 2)) a := fun k a ha =>
    lpLift_iterate_subset k a ⟨y k, iterate_antitone _ _ ha (hy k), rfl⟩
  have hlim := tendsto_lpLift (E := E) (y := y) fun k => by
    simpa using iterate_subset (γ k) (hy k)
  induction δ using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    have ha := ih fun δ' hδ' => hδ δ' (hδ'.trans (Order.lt_add_one_iff.2 le_rfl))
    rw [iterate_succ]
    refine ⟨ha, fun W hW => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim hW)
    obtain ⟨k, hkm, hk⟩ := hδ a (Order.lt_add_one_iff.2 le_rfl) m
    obtain ⟨j, hjk, hj⟩ := hδ a (Order.lt_add_one_iff.2 le_rfl) (k + 1)
    refine ⟨_, ⟨hz k a hk, hm k hkm⟩, _, ⟨hz j a hj, hm j (by omega)⟩, ?_⟩
    calc ε < 1 / 2 := hε
      _ ≤ ‖toStrongDual (y k)‖ := hy' k
      _ ≤ _ := norm_toStrongDual_le_lpLift_sub (by omega) _ _
  | limit a ha ih =>
    rw [iterate_limit ha]
    exact mem_iInter.2 fun b => ih b b.2 fun δ' hδ' => hδ δ' (hδ'.trans b.2)

end lp

section Prod

variable {S : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The functional `(x, t) ↦ g x + t` on the `ℓ¹`-product `S ⊕₁ ℝ`. -/
def l1Lift (g : WeakDual ℝ S) : WeakDual ℝ (WithLp 1 (S × ℝ)) :=
  StrongDual.toWeakDual ((toStrongDual g).comp (WithLp.fstL 1 ℝ S ℝ) + WithLp.sndL 1 ℝ S ℝ)

/-- `l1Lift g (x, t) = g x + t`. -/
@[simp] theorem l1Lift_apply (g : WeakDual ℝ S) (x : WithLp 1 (S × ℝ)) :
    l1Lift g x = g x.fst + x.snd := rfl

/-- `l1Lift` is weak-* continuous. -/
theorem continuous_l1Lift : Continuous (l1Lift (S := S)) :=
  WeakDual.continuous_of_continuous_eval fun x =>
    (WeakDual.eval_continuous x.fst).add continuous_const

/-- `l1Lift` does not decrease norm distances. -/
theorem norm_sub_le_l1Lift_sub (g g' : WeakDual ℝ S) :
    ‖toStrongDual g - toStrongDual g'‖ ≤
      ‖toStrongDual (l1Lift g) - toStrongDual (l1Lift g')‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := (toStrongDual (l1Lift g) - toStrongDual (l1Lift g')).le_opNorm
    (WithLp.toLp 1 (x, (0 : ℝ)))
  rw [WithLp.norm_toLp_fst] at h
  convert h using 2
  simp only [sub_apply]
  change g x - g' x = (g x + 0) - (g' x + 0)
  ring

/-- `l1Lift` maps the dual unit ball of `S` into that of `S ⊕₁ ℝ`. -/
theorem norm_l1Lift_le {g : WeakDual ℝ S} (hg : ‖toStrongDual g‖ ≤ 1) :
    ‖toStrongDual (l1Lift g)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, WithLp.prod_norm_eq_of_L1]
  calc ‖toStrongDual (l1Lift g) x‖ = ‖g x.fst + x.snd‖ := rfl
    _ ≤ ‖g x.fst‖ + ‖x.snd‖ := norm_add_le _ _
    _ ≤ ‖x.fst‖ + ‖x.snd‖ := by
        gcongr
        exact ((toStrongDual g).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)

/-- `l1Lift 0` (the functional `(x, t) ↦ t`) has norm at least one. -/
theorem one_le_norm_l1Lift_zero : 1 ≤ ‖toStrongDual (l1Lift (0 : WeakDual ℝ S))‖ := by
  have h := (toStrongDual (l1Lift (0 : WeakDual ℝ S))).le_opNorm (WithLp.toLp 1 ((0 : S), (1 : ℝ)))
  rw [WithLp.norm_toLp_snd] at h
  have hv : toStrongDual (l1Lift (0 : WeakDual ℝ S)) (WithLp.toLp 1 ((0 : S), (1 : ℝ))) = 1 := by
    change (0 : WeakDual ℝ S) 0 + 1 = 1
    simp
  rw [hv] at h
  simpa using h

/-- If `0` lies in the `a`-th Szlenk iterate of the dual ball of `S`, then the `ℓ¹`-product
`S ⊕₁ ℝ` has a functional of norm at least `1 / 2` (in fact `1`,
`one_le_norm_l1Lift_zero`) in the `a`-th iterate of its dual ball. -/
theorem exists_mem_iterate_l1 {ε : ℝ} {a : Ordinal.{u}}
    (h : (0 : WeakDual ℝ S) ∈ iterate ε (dualBall S) a) :
    ∃ y ∈ iterate ε (dualBall (WithLp 1 (S × ℝ))) a, 1 / 2 ≤ ‖toStrongDual y‖ := by
  have hball : l1Lift '' dualBall S ⊆ dualBall (WithLp 1 (S × ℝ)) := by
    rintro _ ⟨g, hg, rfl⟩
    have h1 : ‖toStrongDual g‖ ≤ 1 := by simpa using hg
    simpa using norm_l1Lift_le h1
  refine ⟨l1Lift 0, image_iterate_subset (X := S) (Y := WithLp 1 (S × ℝ)) continuous_l1Lift
    norm_sub_le_l1Lift_sub hball a ⟨0, h, rfl⟩, ?_⟩
  linarith [one_le_norm_l1Lift_zero (S := S)]

end Prod

end WeakDual.Szlenk
