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

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Data.Real.Pointwise
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field

/-!
# Left-invariant means on discrete groups

A *left-invariant mean* on a group `G` (with the discrete structure) is a positive, normalised
linear functional on the bounded real functions on `G` which is invariant under left translation.
A group admitting one is *amenable* (von Neumann).

## Main statements

* `LeftInvariantMean.averageHom`: averaging an additive family of bounded functions on `G` gives
  an additive map.
* `LeftInvariantMean.nonempty_of_comm`: every commutative group has a left-invariant mean
  (Hahn–Banach with the sublinear functional `f ↦ inf_A sup_x (average of f over A·x)`). The
  proof combines `LeftInvariantMean.exists_linearMap_le_upper` (Hahn–Banach),
  `LeftInvariantMean.apply_mul_left_eq_of_le_upper` (a functional dominated by `upper` is
  invariant) and `LeftInvariantMean.ofLinearMap` (a mean from an invariant linear functional).
  The bound `LeftInvariantMean.upper_translate_sub_le` behind the invariance telescopes the
  averages along `LeftInvariantMean.Avg.powers` (`LeftInvariantMean.avg_powers_translate_sub`,
  `LeftInvariantMean.upper_translate_sub_le_div`) and concludes with
  `le_zero_of_forall_le_div_natCast_add_one`.
* `LeftInvariantMean.nonempty_of_monoidHom`: if `φ : G →* Q` and both `ker φ` and `Q` have
  left-invariant means, so does `G` (amenability is closed under extensions). The proof
  averages over the cosets of `ker φ` (`LeftInvariantMean.cosetAvg`, constant on cosets by
  `LeftInvariantMean.cosetAvg_eq_of_inv_mul_mem`) and transfers the mean of `Q` along this
  averaging operator (`LeftInvariantMean.ofOperator`).
-/

@[expose] public section

open Set Finset

/-- An element of an archimedean ordered field which is at most `C / (n + 1)` for every natural
`n` is nonpositive. -/
theorem le_zero_of_forall_le_div_natCast_add_one {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] [Archimedean α] {a C : α} (h : ∀ n : ℕ, a ≤ C / (n + 1)) : a ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  refine (h n).trans ?_
  rw [zero_add, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  nlinarith

/-- A real function is bounded. -/
def IsBoundedFun {α : Type*} (f : α → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

namespace IsBoundedFun

variable {α β : Type*} {f g : α → ℝ}

theorem const (c : ℝ) : IsBoundedFun (fun _ : α ↦ c) := ⟨|c|, fun _ ↦ le_rfl⟩

theorem zero : IsBoundedFun (0 : α → ℝ) := ⟨0, fun _ ↦ by simp⟩

theorem one : IsBoundedFun (1 : α → ℝ) := ⟨1, fun _ ↦ by simp⟩

theorem add (hf : IsBoundedFun f) (hg : IsBoundedFun g) : IsBoundedFun (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun x ↦ (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem smul (c : ℝ) (hf : IsBoundedFun f) : IsBoundedFun (c • f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|c| * C, fun x ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

theorem neg (hf : IsBoundedFun f) : IsBoundedFun (-f) := by
  simpa using hf.smul (-1)

theorem sub (hf : IsBoundedFun f) (hg : IsBoundedFun g) : IsBoundedFun (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem comp (hf : IsBoundedFun f) (φ : β → α) : IsBoundedFun (f ∘ φ) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x ↦ hC (φ x)⟩

end IsBoundedFun

/-- A left-invariant mean on the bounded real functions on a group `G`. The functional is defined
on all functions; only its values on bounded functions are meaningful. -/
structure LeftInvariantMean (G : Type*) [Group G] where
  /-- The functional. -/
  toFun : (G → ℝ) → ℝ
  map_add' : ∀ f g, IsBoundedFun f → IsBoundedFun g → toFun (f + g) = toFun f + toFun g
  map_smul' : ∀ (c : ℝ) f, IsBoundedFun f → toFun (c • f) = c * toFun f
  mono' : ∀ f g, IsBoundedFun f → IsBoundedFun g → f ≤ g → toFun f ≤ toFun g
  map_one' : toFun 1 = 1
  map_mul_left' : ∀ (h : G) f, IsBoundedFun f → toFun (fun x ↦ f (h * x)) = toFun f

namespace LeftInvariantMean

variable {G : Type*} [Group G] (m : LeftInvariantMean G)

theorem map_const (c : ℝ) : m.toFun (fun _ ↦ c) = c := by
  have : (fun _ : G ↦ c) = c • (1 : G → ℝ) := by ext; simp
  rw [this, m.map_smul' _ _ IsBoundedFun.one, m.map_one', mul_one]

theorem map_zero : m.toFun 0 = 0 :=
  m.map_const 0

theorem map_neg {f : G → ℝ} (hf : IsBoundedFun f) : m.toFun (-f) = -m.toFun f := by
  have := m.map_smul' (-1) f hf
  simpa using this

theorem map_sub {f g : G → ℝ} (hf : IsBoundedFun f) (hg : IsBoundedFun g) :
    m.toFun (f - g) = m.toFun f - m.toFun g := by
  rw [sub_eq_add_neg, m.map_add' _ _ hf hg.neg, m.map_neg hg, ← sub_eq_add_neg]

theorem abs_apply_le {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |m.toFun f| ≤ C := by
  have hf : IsBoundedFun f := ⟨C, hC⟩
  rw [abs_le]
  constructor
  · rw [← m.map_const (-C)]
    exact m.mono' _ _ (IsBoundedFun.const _) hf fun x ↦ (abs_le.mp (hC x)).1
  · rw [← m.map_const C]
    exact m.mono' _ _ hf (IsBoundedFun.const _) fun x ↦ (abs_le.mp (hC x)).2

/-! ### Commutative groups -/

/-- Averaging an additive family of bounded functions on `G` with a left-invariant mean:
`v ↦ m (Φ v)` is additive. -/
def averageHom {V : Type*} [AddCommGroup V] (Φ : V →+ (G → ℝ))
    (hΦ : ∀ v, IsBoundedFun (Φ v)) : V →+ ℝ where
  toFun v := m.toFun (Φ v)
  map_zero' := by rw [_root_.map_zero, m.map_zero]
  map_add' v w := by rw [_root_.map_add, m.map_add' _ _ (hΦ v) (hΦ w)]

@[simp]
theorem averageHom_apply {V : Type*} [AddCommGroup V] (Φ : V →+ (G → ℝ))
    (hΦ : ∀ v, IsBoundedFun (Φ v)) (v : V) : m.averageHom Φ hΦ v = m.toFun (Φ v) :=
  rfl

section Comm

variable (G) in
/-- A finite nonempty family of group elements, used for averaging. -/
structure Avg where
  /-- The index type. -/
  ι : Type
  [fin : Fintype ι]
  [ne : Nonempty ι]
  /-- The elements. -/
  s : ι → G

attribute [instance] Avg.fin Avg.ne

/-- The average of `v` over the index type of `a`. -/
noncomputable def Avg.val (a : Avg G) (v : a.ι → ℝ) : ℝ := (∑ i, v i) / Fintype.card a.ι

omit [Group G] in
theorem Avg.val_le (a : Avg G) {v : a.ι → ℝ} {M : ℝ} (h : ∀ i, v i ≤ M) : a.val v ≤ M := by
  have hc : (0 : ℝ) < Fintype.card a.ι := by exact_mod_cast Fintype.card_pos
  rw [Avg.val, div_le_iff₀ hc]
  calc ∑ i, v i ≤ ∑ _i : a.ι, M := Finset.sum_le_sum fun i _ ↦ h i
    _ = M * Fintype.card a.ι := by simp [mul_comm]

omit [Group G] in
theorem Avg.le_val (a : Avg G) {v : a.ι → ℝ} {M : ℝ} (h : ∀ i, M ≤ v i) : M ≤ a.val v := by
  have := a.val_le (v := fun i ↦ -v i) (M := -M) (fun i ↦ neg_le_neg (h i))
  simp only [Avg.val, Finset.sum_neg_distrib, neg_div] at this
  exact neg_le_neg_iff.mp this

/-- The average of `f` over the translates `a.s i * x`. -/
noncomputable def avg (a : Avg G) (f : G → ℝ) (x : G) : ℝ := a.val fun i ↦ f (a.s i * x)

/-- The supremum over `x` of the averages. -/
noncomputable def supAvg (a : Avg G) (f : G → ℝ) : ℝ := ⨆ x, avg a f x

/-- The sublinear functional `f ↦ inf_a sup_x avg a f x`. -/
noncomputable def upper (f : G → ℝ) : ℝ := ⨅ a : Avg G, supAvg a f

/-- The trivial average. -/
def Avg.one : Avg G := ⟨Unit, fun _ ↦ 1⟩

instance : Nonempty (Avg G) := ⟨Avg.one⟩

theorem abs_avg_le {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a : Avg G) (x : G) :
    |avg a f x| ≤ C := by
  rw [abs_le]
  exact ⟨a.le_val fun i ↦ (abs_le.mp (hC _)).1, a.val_le fun i ↦ (abs_le.mp (hC _)).2⟩

theorem bddAbove_avg {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a : Avg G) :
    BddAbove (range (avg a f)) :=
  ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (abs_avg_le hC a x)).2⟩

theorem neg_le_supAvg {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a : Avg G) :
    -C ≤ supAvg a f :=
  ((abs_le.mp (abs_avg_le hC a 1)).1).trans (le_ciSup (bddAbove_avg hC a) 1)

theorem supAvg_le {f : G → ℝ} {M : ℝ} (a : Avg G) (h : ∀ x, avg a f x ≤ M) : supAvg a f ≤ M :=
  ciSup_le h

theorem bddBelow_supAvg {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    BddBelow (range fun a : Avg G ↦ supAvg a f) :=
  ⟨-C, by rintro _ ⟨a, rfl⟩; exact neg_le_supAvg hC a⟩

theorem upper_le_supAvg {f : G → ℝ} (hf : IsBoundedFun f) (a : Avg G) : upper f ≤ supAvg a f := by
  obtain ⟨C, hC⟩ := hf
  exact ciInf_le (bddBelow_supAvg hC) a

theorem upper_le_of_le {f : G → ℝ} (hf : IsBoundedFun f) {M : ℝ} (h : ∀ x, f x ≤ M) :
    upper f ≤ M :=
  (upper_le_supAvg hf Avg.one).trans <| supAvg_le _ fun x ↦ by
    show (∑ _i : Unit, f (1 * x)) / (Fintype.card Unit : ℝ) ≤ M
    simpa using h x

theorem neg_le_upper {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : -C ≤ upper f :=
  le_ciInf fun a ↦ neg_le_supAvg hC a

/-- The product of two averaging families. -/
def Avg.mul (a b : Avg G) : Avg G := ⟨a.ι × b.ι, fun p ↦ a.s p.1 * b.s p.2⟩

theorem avg_mul_eq (a b : Avg G) (f : G → ℝ) (x : G) :
    avg (a.mul b) f x = b.val fun j ↦ avg a f (b.s j * x) := by
  have e : avg (a.mul b) f x = (∑ p : a.ι × b.ι, f (a.s p.1 * b.s p.2 * x)) /
      (Fintype.card (a.ι × b.ι) : ℝ) := rfl
  rw [e, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Avg.val, avg]
  rw [← Finset.sum_div, div_div]
  simp only [mul_assoc]

theorem avg_mul_comm (hcomm : ∀ a b : G, a * b = b * a) (a b : Avg G) (f : G → ℝ) (x : G) :
    avg (a.mul b) f x = avg (b.mul a) f x := by
  have e : ∀ a b : Avg G, avg (a.mul b) f x = (∑ p : a.ι × b.ι, f (a.s p.1 * b.s p.2 * x)) /
      (Fintype.card (a.ι × b.ι) : ℝ) := fun _ _ ↦ rfl
  rw [e, e, Fintype.card_prod, Fintype.card_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Nat.cast_mul, Nat.cast_mul, mul_comm (Fintype.card a.ι : ℝ), Finset.sum_comm]
  simp only [hcomm (a.s _)]

theorem upper_add_le (hcomm : ∀ a b : G, a * b = b * a) {f g : G → ℝ} (hf : IsBoundedFun f)
    (hg : IsBoundedFun g) : upper (f + g) ≤ upper f + upper g := by
  obtain ⟨C, hC⟩ := id hf
  obtain ⟨D, hD⟩ := id hg
  have key : ∀ a b : Avg G, upper (f + g) ≤ supAvg a f + supAvg b g := by
    intro a b
    refine (upper_le_supAvg (hf.add hg) (a.mul b)).trans ?_
    refine supAvg_le _ fun x ↦ ?_
    have h1 : avg (a.mul b) f x ≤ supAvg a f := by
      rw [avg_mul_eq]
      exact b.val_le fun j ↦ le_ciSup (bddAbove_avg hC a) _
    have h2 : avg (a.mul b) g x ≤ supAvg b g := by
      rw [avg_mul_comm hcomm, avg_mul_eq]
      exact a.val_le fun j ↦ le_ciSup (bddAbove_avg hD b) _
    have hsum : avg (a.mul b) (f + g) x = avg (a.mul b) f x + avg (a.mul b) g x := by
      simp only [avg, Avg.val, Pi.add_apply, Finset.sum_add_distrib, add_div]
    rw [hsum]
    exact add_le_add h1 h2
  have h3 : ∀ b : Avg G, upper (f + g) - supAvg b g ≤ upper f := fun b ↦
    le_ciInf fun a ↦ by linarith [key a b]
  have h4 : upper (f + g) - upper f ≤ upper g := le_ciInf fun b ↦ by linarith [h3 b]
  linarith

theorem upper_smul {c : ℝ} (hc : 0 < c) (f : G → ℝ) : upper (c • f) = c * upper f := by
  have h1 : ∀ a x, avg a (c • f) x = c * avg a f x := by
    intro a x
    simp only [avg, Avg.val, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  simp only [upper, supAvg, h1, ← Real.mul_iSup_of_nonneg hc.le, ← Real.mul_iInf_of_nonneg hc.le]

/-- The averaging family `1, c, c², …, cⁿ`. -/
abbrev Avg.powers (c : G) (n : ℕ) : Avg G := ⟨Fin (n + 1), fun i ↦ c ^ (i : ℕ)⟩

/-- The average of `x ↦ f (c * x) - f x` along `1, c, …, cⁿ` telescopes. -/
theorem avg_powers_translate_sub (f : G → ℝ) (c : G) (n : ℕ) (x : G) :
    avg (Avg.powers c n) (fun x ↦ f (c * x) - f x) x = (f (c ^ (n + 1) * x) - f x) / (n + 1) := by
  simp only [avg, Avg.val, Avg.powers, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (c * (c ^ i * x)) - f (c ^ i * x)) (n + 1)]
  have := Finset.sum_range_sub (fun i ↦ f (c ^ i * x)) (n + 1)
  simp only [pow_zero, one_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← pow_succ']

/-- If `|f| ≤ C`, then `upper` of `x ↦ f (c * x) - f x` is at most `2C / (n + 1)` for all `n`. -/
theorem upper_translate_sub_le_div {f : G → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (c : G) (n : ℕ) :
    upper (fun x ↦ f (c * x) - f x) ≤ 2 * C / (n + 1) := by
  have hb : IsBoundedFun fun x ↦ f (c * x) - f x :=
    (IsBoundedFun.comp ⟨C, hC⟩ (c * ·)).sub ⟨C, hC⟩
  refine (upper_le_supAvg hb (Avg.powers c n)).trans (supAvg_le _ fun x ↦ ?_)
  rw [avg_powers_translate_sub]
  gcongr
  linarith [(abs_le.mp (hC (c ^ (n + 1) * x))).1, (abs_le.mp (hC x)).1,
    (abs_le.mp (hC (c ^ (n + 1) * x))).2, (abs_le.mp (hC x)).2]

/-- The averages along `1, c, c², …, cⁿ` telescope. -/
theorem upper_translate_sub_le (f : G → ℝ) (hf : IsBoundedFun f) (c : G) :
    upper (fun x ↦ f (c * x) - f x) ≤ 0 := by
  obtain ⟨C, hC⟩ := hf
  exact le_zero_of_forall_le_div_natCast_add_one fun n ↦ upper_translate_sub_le_div hC c n

variable (G) in
/-- The bounded real functions on `G`, as a real vector space. -/
def boundedSubmodule : Submodule ℝ (G → ℝ) where
  carrier := {f | IsBoundedFun f}
  add_mem' := IsBoundedFun.add
  zero_mem' := IsBoundedFun.zero
  smul_mem' c _ hf := IsBoundedFun.smul c hf

/-- A linear functional on the bounded functions that is bounded above by every pointwise upper
bound and invariant under left translation is a left-invariant mean (extended by `0` to unbounded
functions). -/
noncomputable def ofLinearMap (L : boundedSubmodule G →ₗ[ℝ] ℝ)
    (hle : ∀ (f : G → ℝ) (hf : IsBoundedFun f) (M : ℝ), (∀ x, f x ≤ M) → L ⟨f, hf⟩ ≤ M)
    (hinv : ∀ (h : G) (f : G → ℝ) (hf : IsBoundedFun f),
      L ⟨fun x ↦ f (h * x), hf.comp (h * ·)⟩ = L ⟨f, hf⟩) : LeftInvariantMean G := by
  classical
  exact {
    toFun := fun f ↦ if hf : IsBoundedFun f then L ⟨f, hf⟩ else 0
    map_add' := fun f g hf hg ↦ by
      rw [dif_pos (hf.add hg), dif_pos hf, dif_pos hg, ← _root_.map_add]
      rfl
    map_smul' := fun c f hf ↦ by
      rw [dif_pos (hf.smul c), dif_pos hf, ← smul_eq_mul, ← _root_.map_smul]
      rfl
    mono' := fun f g hf hg hfg ↦ by
      rw [dif_pos hf, dif_pos hg, ← sub_nonpos, ← _root_.map_sub]
      exact hle _ (hf.sub hg) 0 fun x ↦ sub_nonpos.mpr (hfg x)
    map_one' := by
      rw [dif_pos IsBoundedFun.one]
      have h1 := hle 1 IsBoundedFun.one 1 fun _ ↦ le_rfl
      have h2 := hle (-1) IsBoundedFun.one.neg (-1) fun _ ↦ le_rfl
      have : (⟨-1, IsBoundedFun.one.neg⟩ : boundedSubmodule G) = -⟨1, IsBoundedFun.one⟩ := rfl
      rw [this, _root_.map_neg] at h2
      linarith
    map_mul_left' := fun h f hf ↦ by
      rw [dif_pos (show IsBoundedFun fun x ↦ f (h * x) from hf.comp _), dif_pos hf, hinv] }

/-- A linear functional on the bounded functions dominated by `upper` is invariant under left
translation. -/
theorem apply_mul_left_eq_of_le_upper (L : boundedSubmodule G →ₗ[ℝ] ℝ)
    (hL : ∀ f : boundedSubmodule G, L f ≤ upper f.1) (h : G) {f : G → ℝ}
    (hf : IsBoundedFun f) : L ⟨fun x ↦ f (h * x), hf.comp (h * ·)⟩ = L ⟨f, hf⟩ := by
  have hfh : IsBoundedFun fun x ↦ f (h * x) := hf.comp (h * ·)
  have e1 : L ⟨fun x ↦ f (h * x) - f x, hfh.sub hf⟩ ≤ 0 :=
    (hL _).trans (upper_translate_sub_le f hf h)
  have e2 : L ⟨fun x ↦ (-f) (h * x) - (-f) x, hf.neg.comp (h * ·) |>.sub hf.neg⟩ ≤ 0 :=
    (hL _).trans (upper_translate_sub_le (-f) hf.neg h)
  have s1 : (⟨fun x ↦ f (h * x) - f x, hfh.sub hf⟩ : boundedSubmodule G) =
      ⟨_, hfh⟩ - ⟨f, hf⟩ := rfl
  have s2 : (⟨fun x ↦ (-f) (h * x) - (-f) x, hf.neg.comp (h * ·) |>.sub hf.neg⟩ :
      boundedSubmodule G) = ⟨f, hf⟩ - ⟨_, hfh⟩ := by
    ext x; simp; ring
  rw [s1, _root_.map_sub] at e1
  rw [s2, _root_.map_sub] at e2
  linarith

/-- On a commutative group, by the Hahn–Banach theorem, some linear functional on the bounded
functions is dominated by the sublinear functional `upper`. -/
theorem exists_linearMap_le_upper (hcomm : ∀ a b : G, a * b = b * a) :
    ∃ L : boundedSubmodule G →ₗ[ℝ] ℝ, ∀ f : boundedSubmodule G, L f ≤ upper f.1 := by
  obtain ⟨L, -, hL⟩ := exists_extension_of_le_sublinear (⟨⊥, 0⟩ : boundedSubmodule G →ₗ.[ℝ] ℝ)
    (fun f ↦ upper f.1) (fun c hc f ↦ upper_smul hc f.1) (fun f g ↦ upper_add_le hcomm f.2 g.2)
    (by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_bot] at hx
      subst hx
      simpa using neg_le_upper (C := 0) (f := (0 : G → ℝ)) fun x ↦ by simp)
  exact ⟨L, hL⟩

/-- **Commutative groups are amenable**: a left-invariant mean exists, by the Hahn–Banach theorem
applied to the sublinear functional `upper`. -/
theorem nonempty_of_comm (hcomm : ∀ a b : G, a * b = b * a) :
    Nonempty (LeftInvariantMean G) := by
  obtain ⟨L, hL⟩ := exists_linearMap_le_upper hcomm
  exact ⟨ofLinearMap L (fun f hf M h ↦ (hL ⟨f, hf⟩).trans (upper_le_of_le hf h))
    fun h f hf ↦ apply_mul_left_eq_of_le_upper L hL h hf⟩

end Comm

/-! ### Extensions -/

/-- The average of `f` over the left coset `g • H` of a subgroup `H`, with respect to a
left-invariant mean `mH` on `H`. -/
def cosetAvg {H : Subgroup G} (mH : LeftInvariantMean H) (f : G → ℝ) (g : G) : ℝ :=
  mH.toFun fun k : H ↦ f (g * k)

/-- The coset average of a bounded function depends only on the coset: it agrees at `a` and `b`
whenever `b⁻¹ * a ∈ H`. -/
theorem cosetAvg_eq_of_inv_mul_mem {H : Subgroup G} (mH : LeftInvariantMean H) {f : G → ℝ}
    (hf : IsBoundedFun f) {a b : G} (hab : b⁻¹ * a ∈ H) : cosetAvg mH f a = cosetAvg mH f b := by
  have : (fun k : H ↦ f (a * k)) = fun k : H ↦ f (b * ((⟨_, hab⟩ * k : H) : G)) := by
    ext k; simp [← mul_assoc]
  simp only [cosetAvg, this]
  exact mH.map_mul_left' ⟨_, hab⟩ (fun k : H ↦ f (b * k)) (hf.comp _)

/-- **Transfer of a left-invariant mean.** Let `P` send bounded functions on `G` to bounded
functions on `Q`, additively, homogeneously and monotonically, with `P 1 = 1`, turning left
translation by `h` into left translation by `φ h`. Then `f ↦ mQ (P f)` is a left-invariant mean
on `G`. -/
def ofOperator {Q : Type*} [Group Q] (mQ : LeftInvariantMean Q) (φ : G →* Q)
    (P : (G → ℝ) → Q → ℝ) (hb : ∀ f, IsBoundedFun f → IsBoundedFun (P f))
    (hadd : ∀ f g, IsBoundedFun f → IsBoundedFun g → P (f + g) = P f + P g)
    (hsmul : ∀ (c : ℝ) f, IsBoundedFun f → P (c • f) = c • P f)
    (hmono : ∀ f g, IsBoundedFun f → IsBoundedFun g → f ≤ g → P f ≤ P g)
    (hone : P 1 = fun _ ↦ 1)
    (htrans : ∀ f, IsBoundedFun f → ∀ h : G, P (fun x ↦ f (h * x)) = fun q ↦ P f (φ h * q)) :
    LeftInvariantMean G where
  toFun f := mQ.toFun (P f)
  map_add' f g hf hg := by rw [hadd f g hf hg, mQ.map_add' _ _ (hb f hf) (hb g hg)]
  map_smul' c f hf := by rw [hsmul c f hf, mQ.map_smul' _ _ (hb f hf)]
  mono' f g hf hg hfg := mQ.mono' _ _ (hb f hf) (hb g hg) (hmono f g hf hg hfg)
  map_one' := by rw [hone, mQ.map_const]
  map_mul_left' h f hf := by
    rw [htrans f hf h]
    exact mQ.map_mul_left' (φ h) _ (hb f hf)

/-- **Amenability is closed under extensions.** If `φ : G →* Q` is surjective, and the kernel of
`φ` and the group `Q` have left-invariant means, then so does `G`. -/
theorem nonempty_of_monoidHom {Q : Type*} [Group Q] (φ : G →* Q) (hφ : Function.Surjective φ)
    (hK : Nonempty (LeftInvariantMean φ.ker)) (hQ : Nonempty (LeftInvariantMean Q)) :
    Nonempty (LeftInvariantMean G) := by
  obtain ⟨mK⟩ := hK
  obtain ⟨mQ⟩ := hQ
  -- `F f q` averages `f` over the coset `g · ker φ` of a chosen preimage `g` of `q`.
  refine ⟨mQ.ofOperator φ (fun f q ↦ cosetAvg mK f (hφ q).choose) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro f ⟨C, hC⟩
    exact ⟨C, fun q ↦ mK.abs_apply_le fun k ↦ hC _⟩
  · intro f g hf hg
    ext q
    exact mK.map_add' _ _ (hf.comp _) (hg.comp _)
  · intro c f hf
    ext q
    exact mK.map_smul' c _ (hf.comp _)
  · exact fun f g hf hg hfg q ↦ mK.mono' _ _ (hf.comp _) (hg.comp _) fun k ↦ hfg _
  · ext q
    exact mK.map_const 1
  · intro f hf h
    ext q
    simp only [cosetAvg, ← mul_assoc]
    refine cosetAvg_eq_of_inv_mul_mem mK hf ?_
    simp [MonoidHom.mem_ker, (hφ q).choose_spec, (hφ (φ h * q)).choose_spec]

/-- A version of `nonempty_of_monoidHom` for a hom that need not be surjective: it suffices that
the range has a left-invariant mean. -/
theorem nonempty_of_monoidHom_range {Q : Type*} [Group Q] (φ : G →* Q)
    (hK : Nonempty (LeftInvariantMean φ.ker)) (hQ : Nonempty (LeftInvariantMean φ.range)) :
    Nonempty (LeftInvariantMean G) :=
  nonempty_of_monoidHom φ.rangeRestrict φ.rangeRestrict_surjective
    (by rwa [MonoidHom.ker_rangeRestrict]) hQ

end LeftInvariantMean
