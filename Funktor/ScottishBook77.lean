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
import FormalConjectures.ScottishBook.«77»

/-!
# Scottish Book Problem 77 (a), (b): squares do not determine the space

Proofs of `ScottishBook77.scottish_book_77.parts.a` and `.parts.b` by simple counterexamples (the
statements allow arbitrary spaces).

(b) This is the example of G. Fournier (Proc. Amer. Math. Soc. 29 (1971)), as described by
A. Lytchak (arXiv:2610.00200, 2026, p. 1); we have not seen Fournier's note itself.
Take `A = ℚ` and `B = √2 · ℚ ⊂ ℝ`. The map `(x, y) ↦ (√2 (x - y) / 2, √2 (x + y) / 2)` is the
rotation of the plane by 45 degrees restricted to `ℚ²`; it maps `ℚ²` onto `B²` and preserves the
Euclidean distance, so `A²` and `B²` are isometric. But `A` contains two points at distance `1`,
while all distances in `B` are `0` or irrational.

(a) Our own example (the statement allows non-Hausdorff spaces; it does not reproduce the compact
4-manifolds of Fox cited in the statement file). A block space is a topological sum of indiscrete
blocks; its blocks are the classes of inseparable points, so the multiset of block sizes is a
topological invariant, and the square of a block space is the block space of the products of
sizes. Let `A` have infinitely many blocks of
every size `n ≥ 1` and `B` infinitely many blocks of every size except `4`. Both squares have
infinitely many blocks of every size (`4 = 2 · 2`), so they are homeomorphic, while `A` has a
block of size `4` and `B` does not.
-/

namespace Funktor.ScottishBook77

open WithLp

/-- The set `√2 · ℚ` of real numbers. -/
def sqrtTwoRat : Set ℝ := Set.range fun q : ℚ ↦ √2 * q

lemma sqrt_two_mul_injective : Function.Injective fun q : ℚ ↦ √2 * (q : ℝ) := by
  intro a b h
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ h2 h

/-- The bijection `q ↦ √2 q` from `ℚ` onto `√2 · ℚ`. -/
noncomputable def ratEquiv : ℚ ≃ sqrtTwoRat := Equiv.ofInjective _ sqrt_two_mul_injective

@[simp] lemma ratEquiv_coe (q : ℚ) : (ratEquiv q : ℝ) = √2 * q := rfl

/-- The map `(x, y) ↦ ((x - y) / 2, (x + y) / 2)` as a bijection of `ℚ²`. -/
def rot : ℚ × ℚ ≃ ℚ × ℚ where
  toFun p := ((p.1 - p.2) / 2, (p.1 + p.2) / 2)
  invFun p := (p.1 + p.2, p.2 - p.1)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

/-- The rotation by 45 degrees from `ℚ²` onto `(√2 · ℚ)²`, on the `ℓ²` products. -/
noncomputable def iso : WithLp 2 (ℚ × ℚ) ≃ WithLp 2 (sqrtTwoRat × sqrtTwoRat) :=
  (WithLp.equiv 2 _).trans
    (rot.trans ((Equiv.prodCongr ratEquiv ratEquiv).trans (WithLp.equiv 2 _).symm))

lemma iso_fst (x : WithLp 2 (ℚ × ℚ)) :
    ((iso x).fst : ℝ) = √2 * (((x.fst - x.snd) / 2 : ℚ) : ℝ) := rfl

lemma iso_snd (x : WithLp 2 (ℚ × ℚ)) :
    ((iso x).snd : ℝ) = √2 * (((x.fst + x.snd) / 2 : ℚ) : ℝ) := rfl

lemma sq_sqrt_two_mul_sub (u v : ℝ) : (√2 * u - √2 * v) ^ 2 = 2 * (u - v) ^ 2 := by
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num)]

lemma dist_iso (x y : WithLp 2 (ℚ × ℚ)) : dist (iso x) (iso y) = dist x y := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [prod_dist_eq_add hp, prod_dist_eq_add hp]
  congr 1
  simp only [Subtype.dist_eq, Real.dist_eq, Rat.dist_eq, ENNReal.toReal_ofNat, Real.rpow_two,
    sq_abs, iso_fst, iso_snd]
  rw [sq_sqrt_two_mul_sub, sq_sqrt_two_mul_sub]
  push_cast
  ring

/-- The squares of `ℚ` and `√2 · ℚ` are isometric. -/
noncomputable def isoSq : WithLp 2 (ℚ × ℚ) ≃ᵢ WithLp 2 (sqrtTwoRat × sqrtTwoRat) where
  toEquiv := iso
  isometry_toFun := Isometry.of_dist_eq dist_iso

/-- `ℚ` and `√2 · ℚ` are not isometric. -/
theorem not_isometric (f : ℚ ≃ᵢ sqrtTwoRat) : False := by
  have h := f.dist_eq 0 1
  obtain ⟨a, ha⟩ := (f 0).2
  obtain ⟨b, hb⟩ := (f 1).2
  rw [Subtype.dist_eq, ← ha, ← hb, Rat.dist_eq] at h
  have hab : a - b ≠ 0 := by
    intro hab
    rw [sub_eq_zero.mp hab] at h
    norm_num at h
  have hirr : Irrational (√2 * ((a - b : ℚ) : ℝ)) := irrational_sqrt_two.mul_ratCast hab
  have e : √2 * (a : ℝ) - √2 * b = √2 * ((a - b : ℚ) : ℝ) := by push_cast; ring
  beta_reduce at h
  rw [Real.dist_eq] at h
  rw [e] at h
  simp only [Rat.cast_zero, Rat.cast_one, zero_sub, abs_neg, abs_one] at h
  rcases abs_eq zero_le_one |>.mp h with h1 | h1
  · exact hirr.ne_one h1
  · exact hirr.ne_int (-1) (by rw [h1]; norm_num)

theorem scottish_book_77.parts.b : type_of% ScottishBook77.scottish_book_77.parts.b := by
  intro h
  obtain ⟨f⟩ := h ℚ sqrtTwoRat ⟨isoSq⟩
  exact not_isometric f

-- ### Part (a): sums of indiscrete blocks

/-- A topological sum of indiscrete blocks: block `i` has `s i` points. -/
structure Blocks (ι : Type) (s : ι → ℕ) where
  /-- The block of a point. -/
  blk : ι
  /-- The position of a point in its block. -/
  pt : Fin (s blk)

section Blocks

variable {ι κ : Type} {s : ι → ℕ} {t : κ → ℕ}

lemma Blocks.ext' {x y : Blocks ι s} (h1 : x.blk = y.blk) (h2 : (x.pt : ℕ) = y.pt) : x = y := by
  cases x
  cases y
  simp only at h1
  subst h1
  simp only [Blocks.mk.injEq, heq_eq_eq, true_and]
  exact Fin.ext h2

lemma card_block (i : ι) : Nat.card {y : Blocks ι s // y.blk = i} = s i := by
  rw [← Nat.card_fin (s i)]
  refine (Nat.card_eq_of_bijective
    (fun a : Fin (s i) ↦ (⟨⟨i, a⟩, rfl⟩ : {y : Blocks ι s // y.blk = i}))
    ⟨fun a b h ↦ Fin.ext ?_, fun y ↦ ?_⟩).symm
  · simpa using congrArg (fun y : {y : Blocks ι s // y.blk = i} ↦ (y.1.pt : ℕ)) h
  · obtain ⟨⟨j, b⟩, hj⟩ := y
    simp only at hj
    subst hj
    exact ⟨b, rfl⟩

variable [TopologicalSpace ι] [TopologicalSpace κ]

/-- The open sets are the unions of blocks. -/
instance : TopologicalSpace (Blocks ι s) := TopologicalSpace.induced Blocks.blk inferInstance

lemma continuous_blk : Continuous (Blocks.blk : Blocks ι s → ι) := continuous_induced_dom

lemma continuous_to_blocks {X : Type} [TopologicalSpace X] {f : X → Blocks ι s}
    (h : Continuous fun x ↦ (f x).blk) : Continuous f :=
  continuous_induced_rng.mpr h

lemma inseparable_iff_blk [DiscreteTopology ι] {x y : Blocks ι s} :
    Inseparable x y ↔ x.blk = y.blk := by
  rw [← (Topology.IsInducing.induced (Blocks.blk : Blocks ι s → ι)).inseparable_iff,
    inseparable_iff_eq]

/-- The product of two block spaces is a block space. -/
noncomputable def prodHomeo :
    Blocks ι s × Blocks κ t ≃ₜ Blocks (ι × κ) fun p ↦ s p.1 * t p.2 where
  toFun x := ⟨(x.1.blk, x.2.blk), finProdFinEquiv (x.1.pt, x.2.pt)⟩
  invFun z := (⟨z.blk.1, (finProdFinEquiv.symm z.pt).1⟩, ⟨z.blk.2, (finProdFinEquiv.symm z.pt).2⟩)
  left_inv x := by
    obtain ⟨⟨i, a⟩, ⟨k, b⟩⟩ := x
    simp
  right_inv z := by
    obtain ⟨⟨i, k⟩, c⟩ := z
    show (Blocks.mk (i, k)
      (finProdFinEquiv ((finProdFinEquiv.symm c).1, (finProdFinEquiv.symm c).2)) :
      Blocks (ι × κ) fun p ↦ s p.1 * t p.2) = ⟨(i, k), c⟩
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  continuous_toFun := continuous_to_blocks
    ((continuous_blk.comp continuous_fst).prodMk (continuous_blk.comp continuous_snd))
  continuous_invFun := (continuous_to_blocks (continuous_fst.comp continuous_blk)).prodMk
    (continuous_to_blocks (continuous_snd.comp continuous_blk))

/-- Block spaces with a size-preserving bijection of blocks are homeomorphic. -/
noncomputable def reindex [DiscreteTopology ι] [DiscreteTopology κ] (σ : ι ≃ κ)
    (hσ : ∀ i, t (σ i) = s i) : Blocks ι s ≃ₜ Blocks κ t where
  toFun x := ⟨σ x.blk, Fin.cast (hσ x.blk).symm x.pt⟩
  invFun y := ⟨σ.symm y.blk, Fin.cast (by rw [← hσ, σ.apply_symm_apply]) y.pt⟩
  left_inv x := Blocks.ext' (σ.symm_apply_apply x.blk) (by simp)
  right_inv y := Blocks.ext' (σ.apply_symm_apply y.blk) (by simp)
  continuous_toFun :=
    continuous_to_blocks ((continuous_of_discreteTopology (f := ⇑σ)).comp continuous_blk)
  continuous_invFun :=
    continuous_to_blocks ((continuous_of_discreteTopology (f := ⇑σ.symm)).comp continuous_blk)

/-- Block spaces with equivalent families of blocks of each size are homeomorphic. -/
noncomputable def homeoOfFibers [DiscreteTopology ι] [DiscreteTopology κ]
    (e : ∀ k, {i // s i = k} ≃ {j // t j = k}) :
    Blocks ι s ≃ₜ Blocks κ t :=
  reindex ((Equiv.sigmaFiberEquiv s).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv t))) fun i ↦ (e (s i) ⟨i, rfl⟩).2

end Blocks

/-- The block sizes of `A`: every size `n + 1`, each infinitely often. -/
def sA : ℕ × ℕ → ℕ := fun p ↦ p.1 + 1

/-- The block sizes of `B`: every size except `4`, each infinitely often. -/
def sB : {n : ℕ // n ≠ 3} × ℕ → ℕ := fun p ↦ p.1.1 + 1

/-- Block sizes of a square. -/
def sq {ι : Type} (s : ι → ℕ) : ι × ι → ℕ := fun p ↦ s p.1 * s p.2

lemma isEmpty_fiber_zero_A : IsEmpty {p // sq sA p = 0} :=
  ⟨fun ⟨p, hp⟩ ↦ by simp [sq, sA] at hp⟩

lemma isEmpty_fiber_zero_B : IsEmpty {p // sq sB p = 0} :=
  ⟨fun ⟨p, hp⟩ ↦ by simp [sq, sB] at hp⟩

lemma infinite_fiber_A {k : ℕ} (hk : k ≠ 0) : Infinite {p // sq sA p = k} :=
  Infinite.of_injective (fun j : ℕ ↦ (⟨((k - 1, j), (0, 0)), by simp [sq, sA]; omega⟩ :
    {p // sq sA p = k})) fun j j' h ↦ by simpa using congrArg (fun p ↦ p.1.1.2) h

lemma infinite_fiber_B {k : ℕ} (hk : k ≠ 0) : Infinite {p // sq sB p = k} := by
  by_cases h4 : k = 4
  · subst h4
    exact Infinite.of_injective (fun j : ℕ ↦ (⟨((⟨1, by decide⟩, j), (⟨1, by decide⟩, 0)),
      by simp [sq, sB]⟩ : {p // sq sB p = 4})) fun j j' h ↦ by
        simpa using congrArg (fun p ↦ p.1.1.2) h
  · exact Infinite.of_injective (fun j : ℕ ↦ (⟨((⟨k - 1, by omega⟩, j), (⟨0, by decide⟩, 0)),
      by simp [sq, sB]; omega⟩ : {p // sq sB p = k})) fun j j' h ↦ by
        simpa using congrArg (fun p ↦ p.1.1.2) h

/-- The fibres of the block sizes of `A²` and `B²` are equivalent. -/
noncomputable def fiberEquiv (k : ℕ) : {p // sq sA p = k} ≃ {p // sq sB p = k} := by
  by_cases hk : k = 0
  · subst hk
    have := isEmpty_fiber_zero_A
    have := isEmpty_fiber_zero_B
    exact Equiv.equivOfIsEmpty _ _
  · have := infinite_fiber_A hk
    have := infinite_fiber_B hk
    exact Classical.choice nonempty_equiv_of_countable

/-- `A² ≃ B²`. -/
noncomputable def squaresHomeo :
    Blocks (ℕ × ℕ) sA × Blocks (ℕ × ℕ) sA ≃ₜ
      Blocks ({n : ℕ // n ≠ 3} × ℕ) sB × Blocks ({n : ℕ // n ≠ 3} × ℕ) sB :=
  prodHomeo.trans ((homeoOfFibers fiberEquiv).trans prodHomeo.symm)

/-- `A` and `B` are not homeomorphic: `A` has a block with four points, `B` has none. -/
theorem not_homeomorphic (h : Blocks (ℕ × ℕ) sA ≃ₜ Blocks ({n : ℕ // n ≠ 3} × ℕ) sB) : False := by
  let x : Blocks (ℕ × ℕ) sA := ⟨(3, 0), (0 : Fin 4)⟩
  have e : {y : Blocks (ℕ × ℕ) sA // y.blk = x.blk} ≃
      {z : Blocks ({n : ℕ // n ≠ 3} × ℕ) sB // z.blk = (h x).blk} :=
    h.toEquiv.subtypeEquiv fun y ↦ (inseparable_iff_blk.symm.trans
      h.isInducing.inseparable_iff.symm).trans inseparable_iff_blk
  have hc := Nat.card_congr e
  rw [card_block, card_block] at hc
  exact (h x).blk.1.2 (by simp [sA, sB, x] at hc; omega)

theorem scottish_book_77.parts.a : type_of% ScottishBook77.scottish_book_77.parts.a := by
  intro h
  obtain ⟨f⟩ := h _ _ ⟨squaresHomeo⟩
  exact not_homeomorphic f

end Funktor.ScottishBook77
