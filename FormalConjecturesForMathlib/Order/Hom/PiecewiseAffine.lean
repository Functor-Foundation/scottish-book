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

public import FormalConjecturesForMathlib.Order.Hom.Glue
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Piecewise affine order automorphisms of the real line

Building blocks for constructions with homeomorphisms of the line, done with order
automorphisms (an order automorphism of `ℝ` is a homeomorphism, `OrderIso.toHomeomorph`).

## Main definitions

* `OrderIso.join f g c`: equal to `f` on `Iic c` and to `g` on `Ioi c`, when `f c = g c`;
* `OrderIso.affine a b`: the map `x ↦ a * x + b` for `0 < a`;
* `OrderIso.bump`: the piecewise affine automorphism supported on `[a, b]` with `p ↦ q`;
* `OrderIso.ofSeq`: the piecewise affine automorphism with `k ↦ y k` on the integers, for a
  strictly increasing sequence `y : ℤ → ℝ` unbounded in both directions.

## Main statements

* `OrderIso.pairwise_disjoint_zpow_image_Ico`: if `p < T p`, the sets `T ^ k '' [p, T p)` are
  pairwise disjoint;
* `OrderIso.exists_supportedOn_eqOn`: an automorphism agreeing with `f` on `[c, d]` and supported
  on `[a, b]`, whenever `[c, d]` and its image under `f` lie in `(a, b)`. It is proved by
  correcting `f` with bumps (`OrderIso.exists_supportedOn_eqOn_of_inv_mul`), first to fix `c`
  (`OrderIso.exists_supportedOn_eqOn_of_apply_left_eq`), then to fix `d` as well
  (`OrderIso.exists_supportedOn_Icc_eqOn_of_apply_eq`).
-/

@[expose] public section

open Function Set

namespace OrderIso

section Join

variable {α : Type*} [LinearOrder α]

/-- The function underlying `OrderIso.join`. -/
def joinFun (f g : α ≃o α) (c : α) (x : α) : α := if x ≤ c then f x else g x

theorem strictMono_joinFun (f g : α ≃o α) {c : α} (h : f c = g c) :
    StrictMono (joinFun f g c) := by
  intro x y hxy
  simp only [joinFun]
  split_ifs with hx hy hy
  · exact f.strictMono hxy
  · calc f x ≤ f c := f.monotone hx
      _ = g c := h
      _ < g y := g.strictMono (not_le.1 hy)
  · exact absurd (hxy.le.trans hy) hx
  · exact g.strictMono hxy

theorem joinFun_symm (f g : α ≃o α) {c : α} (h : f c = g c) (x : α) :
    joinFun f.symm g.symm (f c) (joinFun f g c x) = x := by
  simp only [joinFun]
  by_cases hx : x ≤ c
  · simp [hx, f.le_iff_le]
  · have : ¬ g x ≤ f c := by
      rw [h, g.le_iff_le]
      exact hx
    simp [hx, this]

/-- The automorphism equal to `f` on `Iic c` and to `g` on `Ioi c`, when `f c = g c`. -/
def join (f g : α ≃o α) (c : α) (h : f c = g c) : α ≃o α where
  toFun := joinFun f g c
  invFun := joinFun f.symm g.symm (f c)
  left_inv := joinFun_symm f g h
  right_inv x := by
    have h' : f.symm (f c) = g.symm (f c) := by
      rw [f.symm_apply_apply, h, g.symm_apply_apply]
    have := joinFun_symm f.symm g.symm h' x
    simpa using this
  map_rel_iff' := (strictMono_joinFun f g h).le_iff_le

theorem join_apply_of_le {f g : α ≃o α} {c : α} (h : f c = g c) {x : α} (hx : x ≤ c) :
    join f g c h x = f x := if_pos hx

theorem join_apply_of_lt {f g : α ≃o α} {c : α} (h : f c = g c) {x : α} (hx : c < x) :
    join f g c h x = g x := if_neg (not_le.2 hx)

end Join

section FundamentalDomain

variable {α : Type*} [LinearOrder α]

theorem zpow_apply_strictMono (T : α ≃o α) {p : α} (hp : p < T p) :
    StrictMono fun k : ℤ ↦ (T ^ k) p := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  rw [zpow_add_one]
  exact (T ^ k).strictMono hp

theorem zpow_image_Ico (T : α ≃o α) (p : α) (k : ℤ) :
    (T ^ k) '' Ico p (T p) = Ico ((T ^ k) p) ((T ^ (k + 1)) p) := by
  rw [OrderIso.image_Ico, zpow_add_one]
  rfl

/-- If `p < T p`, the images of the fundamental domain `[p, T p)` under the powers of `T` are
pairwise disjoint. -/
theorem pairwise_disjoint_zpow_image_Ico (T : α ≃o α) {p : α} (hp : p < T p) :
    Pairwise (Disjoint on fun k : ℤ ↦ (T ^ k) '' Ico p (T p)) := by
  have hmono := T.zpow_apply_strictMono hp
  intro i j hij
  simp only [onFun, zpow_image_Ico]
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.2 fun x hx hx' ↦
      (hx.2.trans_le (hmono.monotone (Int.add_one_le_iff.2 h))).not_ge hx'.1
  · exact Set.disjoint_left.2 fun x hx hx' ↦
      (hx'.2.trans_le (hmono.monotone (Int.add_one_le_iff.2 h))).not_ge hx.1

end FundamentalDomain

/-! ### Affine maps and bumps of the real line -/

/-- The affine automorphism `x ↦ a * x + b` of `ℝ`, for `0 < a`. -/
noncomputable def affine (a b : ℝ) (ha : 0 < a) : ℝ ≃o ℝ where
  toFun x := a * x + b
  invFun y := (y - b) / a
  left_inv x := by field_simp; ring
  right_inv y := by field_simp; ring
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, add_le_add_iff_right]
    exact mul_le_mul_iff_of_pos_left ha

@[simp] theorem affine_apply (a b : ℝ) (ha : 0 < a) (x : ℝ) : affine a b ha x = a * x + b := rfl

section Bump

variable {a b p q : ℝ}

theorem bump_slope_left_pos (hp : a < p) (hq : a < q) : 0 < (q - a) / (p - a) :=
  div_pos (sub_pos.2 hq) (sub_pos.2 hp)

theorem bump_slope_right_pos (hp : p < b) (hq : q < b) : 0 < (b - q) / (b - p) :=
  div_pos (sub_pos.2 hq) (sub_pos.2 hp)

/-- The left piece of `OrderIso.bump`: the affine map fixing `a` with `p ↦ q`. -/
noncomputable def bumpLeft (hp : a < p) (hq : a < q) : ℝ ≃o ℝ :=
  affine ((q - a) / (p - a)) (a - (q - a) / (p - a) * a) (bump_slope_left_pos hp hq)

/-- The right piece of `OrderIso.bump`: the affine map fixing `b` with `p ↦ q`. -/
noncomputable def bumpRight (hp : p < b) (hq : q < b) : ℝ ≃o ℝ :=
  affine ((b - q) / (b - p)) (b - (b - q) / (b - p) * b) (bump_slope_right_pos hp hq)

theorem bumpLeft_apply (hp : a < p) (hq : a < q) (x : ℝ) :
    bumpLeft hp hq x = a + (q - a) / (p - a) * (x - a) := by
  simp only [bumpLeft, affine_apply]; ring

theorem bumpRight_apply (hp : p < b) (hq : q < b) (x : ℝ) :
    bumpRight hp hq x = b + (b - q) / (b - p) * (x - b) := by
  simp only [bumpRight, affine_apply]; ring

theorem bumpLeft_apply_self (hp : a < p) (hq : a < q) : bumpLeft hp hq p = q := by
  rw [bumpLeft_apply]
  field_simp [(sub_pos.2 hp).ne']
  ring

theorem bumpRight_apply_self (hp : p < b) (hq : q < b) : bumpRight hp hq p = q := by
  rw [bumpRight_apply]
  field_simp [(sub_pos.2 hp).ne']
  ring

theorem bumpLeft_right_eq (hp : a < p) (hq : a < q) (hp' : p < b) (hq' : q < b) :
    bumpLeft hp hq p = bumpRight hp' hq' p := by
  rw [bumpLeft_apply_self, bumpRight_apply_self]

/-- The piecewise affine bump: an automorphism of `ℝ` supported on `[a, b]` with `p ↦ q`, for
`p, q ∈ (a, b)`. -/
noncomputable def bump (hp : a < p) (hq : a < q) (hp' : p < b) (hq' : q < b) : ℝ ≃o ℝ :=
  (join (bumpLeft hp hq) (bumpRight hp' hq') p (bumpLeft_right_eq hp hq hp' hq')).restrictIcc
    (a := a) (b := b)
    (by rw [join_apply_of_le _ hp.le, bumpLeft_apply]; ring)
    (by rw [join_apply_of_lt _ (hp'), bumpRight_apply]; ring)

variable (hp : a < p) (hq : a < q) (hp' : p < b) (hq' : q < b)

theorem bump_apply_of_le_of_mem {x : ℝ} (hx : x ∈ Icc a b) (hxp : x ≤ p) :
    bump hp hq hp' hq' x = a + (q - a) / (p - a) * (x - a) := by
  rw [bump, restrictIcc_apply_of_mem _ _ hx, join_apply_of_le _ hxp, bumpLeft_apply]

theorem bump_apply_of_lt_of_mem {x : ℝ} (hx : x ∈ Icc a b) (hxp : p < x) :
    bump hp hq hp' hq' x = b + (b - q) / (b - p) * (x - b) := by
  rw [bump, restrictIcc_apply_of_mem _ _ hx, join_apply_of_lt _ hxp, bumpRight_apply]

theorem bump_apply_self : bump hp hq hp' hq' p = q := by
  rw [bump_apply_of_le_of_mem hp hq hp' hq' ⟨hp.le, hp'.le⟩ le_rfl]
  field_simp [(sub_pos.2 hp).ne']
  ring

theorem supportedOn_bump : (bump hp hq hp' hq').SupportedOn (Icc a b) :=
  supportedOn_restrictIcc _ _

theorem bump_apply_left : bump hp hq hp' hq' a = a := by
  rw [bump_apply_of_le_of_mem hp hq hp' hq' ⟨le_rfl, (hp.trans hp').le⟩ hp.le]; ring

theorem bump_apply_right : bump hp hq hp' hq' b = b := by
  rw [bump_apply_of_lt_of_mem hp hq hp' hq' ⟨(hp.trans hp').le, le_rfl⟩ hp']; ring

theorem supportedOn_Ioo_bump : (bump hp hq hp' hq').SupportedOn (Ioo a b) := by
  intro x hx
  by_cases hx' : x ∈ Icc a b
  · rcases eq_or_lt_of_le hx'.1 with h | h
    · rw [← h, bump_apply_left]
    · rcases eq_or_lt_of_le hx'.2 with h' | h'
      · rw [h', bump_apply_right]
      · exact absurd ⟨h, h'⟩ hx
  · exact supportedOn_bump hp hq hp' hq' x hx'

end Bump

/-! ### Piecewise affine maps through a bi-infinite sequence -/

section Seq

variable (y : ℤ → ℝ)

/-- The piecewise affine function with `k ↦ y k` for every integer `k`. -/
noncomputable def seqFun (t : ℝ) : ℝ :=
  y ⌊t⌋ + (t - ⌊t⌋) * (y (⌊t⌋ + 1) - y ⌊t⌋)

variable {y}

theorem seqFun_intCast (k : ℤ) : seqFun y k = y k := by simp [seqFun]

theorem seqFun_lt_succ (hy : StrictMono y) (t : ℝ) : seqFun y t < y (⌊t⌋ + 1) := by
  have h1 : t - ⌊t⌋ < 1 := by linarith [Int.lt_floor_add_one t]
  have h2 : 0 < y (⌊t⌋ + 1) - y ⌊t⌋ := sub_pos.2 (hy (lt_add_one _))
  have := mul_lt_mul_of_pos_right h1 h2
  simp only [seqFun]
  linarith

theorem le_seqFun (hy : StrictMono y) (t : ℝ) : y ⌊t⌋ ≤ seqFun y t := by
  have h1 : 0 ≤ t - ⌊t⌋ := sub_nonneg.2 (Int.floor_le t)
  have h2 : 0 ≤ y (⌊t⌋ + 1) - y ⌊t⌋ := (sub_pos.2 (hy (lt_add_one _))).le
  simp only [seqFun]
  nlinarith

theorem strictMono_seqFun (hy : StrictMono y) : StrictMono (seqFun y) := by
  intro t s hts
  rcases (Int.floor_mono hts.le).lt_or_eq with h | h
  · calc seqFun y t < y (⌊t⌋ + 1) := seqFun_lt_succ hy t
      _ ≤ y ⌊s⌋ := hy.monotone (Int.add_one_le_iff.2 h)
      _ ≤ seqFun y s := le_seqFun hy s
  · have h2 : 0 < y (⌊t⌋ + 1) - y ⌊t⌋ := sub_pos.2 (hy (lt_add_one _))
    simp only [seqFun, ← h]
    nlinarith

theorem surjective_seqFun (hy : StrictMono y) (hbot : ∀ r, ∃ k, y k < r)
    (htop : ∀ r, ∃ k, r < y k) : Surjective (seqFun y) := by
  intro v
  obtain ⟨K, hK⟩ := htop v
  obtain ⟨k₀, hk₀⟩ := hbot v
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z ↦ y z ≤ v)
    ⟨K, fun z hz ↦ (hy.lt_iff_lt.1 (hz.trans_lt hK)).le⟩ ⟨k₀, hk₀.le⟩
  have hk1 : v < y (k + 1) := by
    by_contra hle
    exact absurd (hmax _ (not_lt.1 hle)) (by omega)
  have hd : 0 < y (k + 1) - y k := sub_pos.2 (hy (lt_add_one _))
  set u := (v - y k) / (y (k + 1) - y k)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hk) hd.le
  have hu1 : u < 1 := (div_lt_one hd).2 (by linarith)
  have hfl : ⌊(k : ℝ) + u⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨k + u, ?_⟩
  simp only [seqFun, hfl]
  simp only [add_sub_cancel_left, u]
  field_simp
  ring

/-- The piecewise affine automorphism of `ℝ` with `k ↦ y k`, for a strictly increasing sequence
`y : ℤ → ℝ` unbounded in both directions. -/
noncomputable def ofSeq (hy : StrictMono y) (hbot : ∀ r, ∃ k, y k < r)
    (htop : ∀ r, ∃ k, r < y k) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (strictMono_seqFun hy) (surjective_seqFun hy hbot htop)

theorem ofSeq_apply_intCast (hy : StrictMono y) (hbot : ∀ r, ∃ k, y k < r)
    (htop : ∀ r, ∃ k, r < y k) (k : ℤ) : ofSeq hy hbot htop k = y k :=
  seqFun_intCast k

end Seq

/-! ### Extension of a restriction -/

/-- If `B` is supported on `s` and some automorphism supported on `s` agrees with `B⁻¹ * f` on
`I`, then some automorphism supported on `s` agrees with `f` on `I`. -/
theorem exists_supportedOn_eqOn_of_inv_mul {α : Type*} [LinearOrder α] {B f : α ≃o α}
    {s I : Set α} (hB : B.SupportedOn s)
    (h : ∃ g : α ≃o α, g.SupportedOn s ∧ ∀ x ∈ I, g x = (B⁻¹ * f) x) :
    ∃ g : α ≃o α, g.SupportedOn s ∧ ∀ x ∈ I, g x = f x := by
  obtain ⟨g, hg, hgI⟩ := h
  refine ⟨B * g, hB.mul hg, fun x hx ↦ ?_⟩
  change B (g x) = f x
  rw [hgI x hx]
  exact B.apply_symm_apply (f x)

/-- An automorphism fixing `c` and `d` agrees on `[c, d]` with an automorphism supported on
`[c, d]`. -/
theorem exists_supportedOn_Icc_eqOn_of_apply_eq {α : Type*} [LinearOrder α] (w : α ≃o α)
    {c d : α} (hc : w c = c) (hd : w d = d) :
    ∃ g : α ≃o α, g.SupportedOn (Icc c d) ∧ ∀ x ∈ Icc c d, g x = w x :=
  ⟨w.restrictIcc hc hd, supportedOn_restrictIcc _ _, fun _ hx ↦ restrictIcc_apply_of_mem _ _ hx⟩

/-- For an automorphism `u` of `ℝ` fixing `c` and `c < d < b` with `u d < b`, some automorphism
supported on `[c, b]` agrees with `u` on `[c, d]`. -/
theorem exists_supportedOn_eqOn_of_apply_left_eq (u : ℝ ≃o ℝ) {b c d : ℝ} (hcd : c < d)
    (hdb : d < b) (huc : u c = c) (hudb : u d < b) :
    ∃ g : ℝ ≃o ℝ, g.SupportedOn (Icc c b) ∧ ∀ x ∈ Icc c d, g x = u x := by
  have hcud : c < u d := huc ▸ u.strictMono hcd
  set B := bump hcd hcud hdb hudb
  refine exists_supportedOn_eqOn_of_inv_mul (B := B) (supportedOn_bump _ _ _ _) ?_
  obtain ⟨g, hg, hgI⟩ := exists_supportedOn_Icc_eqOn_of_apply_eq (B⁻¹ * u)
    (show B.symm (u c) = c by rw [huc, B.symm_apply_eq, bump_apply_left])
    (show B.symm (u d) = d by rw [B.symm_apply_eq, bump_apply_self])
  exact ⟨g, hg.mono (Icc_subset_Icc_right hdb.le), hgI⟩

/-- For an automorphism `f` of `ℝ` and `a < c < d < b` with `a < f c` and `f d < b`, some
automorphism supported on `[a, b]` agrees with `f` on `[c, d]`. -/
theorem exists_supportedOn_eqOn (f : ℝ ≃o ℝ) {a b c d : ℝ} (hac : a < c) (hcd : c < d)
    (hdb : d < b) (hfc : a < f c) (hfd : f d < b) :
    ∃ g : ℝ ≃o ℝ, g.SupportedOn (Icc a b) ∧ ∀ x ∈ Icc c d, g x = f x := by
  have hfcd : f c < f d := f.strictMono hcd
  set B := bump hac hfc (hcd.trans hdb) (hfcd.trans hfd)
  refine exists_supportedOn_eqOn_of_inv_mul (B := B) (supportedOn_bump _ _ _ _) ?_
  have huc : B.symm (f c) = c := by rw [B.symm_apply_eq, bump_apply_self]
  have hudb : B.symm (f d) < b := by
    rw [← B.symm_apply_eq.2 (bump_apply_right _ _ _ _).symm]
    exact B.symm.strictMono hfd
  obtain ⟨g, hg, hgI⟩ := exists_supportedOn_eqOn_of_apply_left_eq (B⁻¹ * f) hcd hdb huc hudb
  exact ⟨g, hg.mono (Icc_subset_Icc_left hac.le), hgI⟩

end OrderIso
