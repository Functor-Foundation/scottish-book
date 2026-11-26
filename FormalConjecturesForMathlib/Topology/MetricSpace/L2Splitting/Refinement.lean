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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Commute
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# The Boolean algebra of `ℓ²`-splittings of a bounded metric space

An `ℓ²`-splitting is determined by its first projection. Two splittings whose projections
commute have a common refinement (A. Lytchak, *A question of Ulam and a theorem of de Rham*,
arXiv:2610.00200, 2026, Lemma 2.1): the composition of the first projections is again the first
projection of a splitting. In a bounded metric space all splittings at a base point commute
(`Metric.L2Splitting.fst_comp_fst_comm`), and they form a Boolean algebra (Lytchak,
Subsection 6.1): the meet composes the first projections, the complement exchanges the two
factors, and `s ≤ t` means that the first fibre of `s` lies in the first fibre of `t`.

The Boolean algebra axioms are transported along the injective map `s ↦ s.pullback` into the
idempotents of a commutative subring of `Module.End ℝ V`, where `V` is the span of the
squared-distance kernels.

## Main definitions

* `Metric.L2Splitting.meet`: the common refinement of two splittings with commuting projections.
* `Metric.L2Splitting.instBooleanAlgebra`: the Boolean algebra of splittings of a bounded space.

## Main statements

* `Metric.L2Splitting.ext`: a splitting is determined by its first projection.
* `Metric.L2Splitting.le_iff`, `Metric.L2Splitting.le_iff_range_subset`: the order.
* `Metric.L2Splitting.range_inf`: the first fibre of `s ⊓ t` is the intersection of the first
  fibres.
* `Metric.L2Splitting.disjoint_iff`: disjointness of splittings.
* `Metric.L2Splitting.dist_sq_sup_fst_of_disjoint`: for disjoint `s`, `t` the squared distances
  in the first fibre of `s ⊔ t` are the sums of those in the first fibres of `s` and `t`.
-/

@[expose] public section

namespace Metric.L2Splitting

variable {X : Type*} [MetricSpace X] {o : X}

/-! ### A splitting is determined by its first projection -/

/-- The second projection is determined by the first one: `snd x` is the point of the second
fibre nearest to `x`. -/
lemma snd_eq_of_fst_eq {s t : L2Splitting X o} (h : ∀ x, s.fst x = t.fst x) (x : X) :
    s.snd x = t.snd x := by
  have hy : s.fst (t.snd x) = o := by rw [h]; exact t.fst_snd x
  have hy' : s.snd (t.snd x) = t.snd x := s.swap.fst_eq_self_iff.mpr hy
  have h1 := s.dist_sq x (t.snd x)
  have h2 := t.dist_sq x (t.snd x)
  rw [hy, hy', h x] at h1
  rw [t.fst_snd, t.snd_snd, dist_self] at h2
  have : dist (s.snd x) (t.snd x) ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

@[ext] lemma ext {s t : L2Splitting X o} (h : ∀ x, s.fst x = t.fst x) : s = t := by
  have h' := snd_eq_of_fst_eq h
  cases s
  cases t
  simp only [mk.injEq]
  exact ⟨funext h, funext h'⟩

/-! ### The trivial splittings, the complement and the order -/

/-- The splitting with first fibre `X` and second fibre `{o}`. -/
instance : Top (L2Splitting X o) where
  top :=
    { fst := id
      snd := fun _ ↦ o
      dist_sq := fun x y ↦ by simp
      fst_fst := fun _ ↦ rfl
      snd_snd := fun _ ↦ rfl
      fst_snd := fun _ ↦ rfl
      snd_fst := fun _ ↦ rfl
      exists_fst_snd := fun x _ ↦ ⟨x, rfl, rfl⟩ }

/-- The splitting with first fibre `{o}` and second fibre `X`. -/
instance : Bot (L2Splitting X o) where
  bot := (⊤ : L2Splitting X o).swap

instance : Compl (L2Splitting X o) where
  compl s := s.swap

/-- `s ≤ t` iff the first projection of `t` fixes the first fibre of `s`. -/
instance : LE (L2Splitting X o) where
  le s t := ∀ x, t.fst (s.fst x) = s.fst x

instance : LT (L2Splitting X o) where
  lt s t := s ≤ t ∧ ¬ t ≤ s

@[simp] lemma top_fst (x : X) : (⊤ : L2Splitting X o).fst x = x := rfl

@[simp] lemma top_snd (x : X) : (⊤ : L2Splitting X o).snd x = o := rfl

@[simp] lemma bot_fst (x : X) : (⊥ : L2Splitting X o).fst x = o := rfl

@[simp] lemma bot_snd (x : X) : (⊥ : L2Splitting X o).snd x = x := rfl

@[simp] lemma compl_fst (s : L2Splitting X o) (x : X) : sᶜ.fst x = s.snd x := rfl

@[simp] lemma compl_snd (s : L2Splitting X o) (x : X) : sᶜ.snd x = s.fst x := rfl

lemma le_def {s t : L2Splitting X o} : s ≤ t ↔ ∀ x, t.fst (s.fst x) = s.fst x := Iff.rfl

lemma le_iff_range_subset {s t : L2Splitting X o} :
    s ≤ t ↔ Set.range s.fst ⊆ Set.range t.fst := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact ⟨s.fst x, h x⟩
  · intro h x
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    rw [← hy, t.fst_fst]

/-! ### Pull-backs -/

@[simp] lemma pullback_top : (⊤ : L2Splitting X o).pullback = 1 := by
  ext f z
  rfl

@[simp] lemma pullback_bot : (⊥ : L2Splitting X o).pullback = 0 := by
  ext f z
  show (f : X → ℝ) o = 0
  exact apply_base_eq_zero o f.2

lemma pullback_compl (s : L2Splitting X o) : sᶜ.pullback = 1 - s.pullback := by
  ext f z
  have := congrArg (fun g : sqDistKernelSpan o ↦ (g : X → ℝ) z) (s.sub_pullback f)
  exact this.symm

lemma pullback_mul_apply (s t : L2Splitting X o) (f : sqDistKernelSpan o) (z : X) :
    ((s.pullback * t.pullback) f : X → ℝ) z = (f : X → ℝ) (t.fst (s.fst z)) := rfl

lemma pullback_idem (s : L2Splitting X o) : s.pullback * s.pullback = s.pullback :=
  LinearMap.ext s.pullback_pullback

/-- A splitting is determined by its pull-back on the span of the kernels. -/
lemma pullback_injective :
    Function.Injective (fun s : L2Splitting X o ↦ s.pullback) := by
  intro s t h
  ext z
  apply sqDistKernel_injective o
  ext x
  have := congrArg (fun P : sqDistKernelSpan o →ₗ[ℝ] sqDistKernelSpan o ↦
    ((P ⟨sqDistKernel o x, Submodule.subset_span ⟨x, rfl⟩⟩ : sqDistKernelSpan o) : X → ℝ) z) h
  simp only [pullback_apply] at this
  rw [sqDistKernel_comm o (s.fst z), sqDistKernel_comm o (t.fst z)]
  exact this

/-! ### Common refinement (Lytchak, Lemma 2.1) -/

/-- The common refinement of two splittings whose projections commute: its first fibre is the
intersection of the first fibres (Lytchak, Lemma 2.1). -/
noncomputable def meet (s t : L2Splitting X o) (h₁ : ∀ z, s.fst (t.fst z) = t.fst (s.fst z))
    (h₂ : ∀ z, s.fst (t.snd z) = t.snd (s.fst z)) : L2Splitting X o where
  fst z := s.fst (t.fst z)
  snd z := s.point (t.snd z) z
  dist_sq x y := by
    rw [s.dist_sq x y, s.dist_sq (s.point _ x) (s.point _ y), s.fst_point, s.fst_point,
      s.snd_point, s.snd_point, t.dist_sq (s.fst x) (s.fst y), h₁, h₁, h₂, h₂]
    ring
  fst_fst z := by rw [← h₁ (t.fst z), s.fst_fst, t.fst_fst]
  snd_snd z := by
    apply s.ext_point
    · rw [s.fst_point, s.fst_point, h₂, s.fst_point, h₂, t.snd_snd]
    · rw [s.snd_point, s.snd_point]
  fst_snd z := by
    rw [h₁, s.fst_point, h₂, t.fst_snd]
  snd_fst z := by
    apply s.ext_point
    · rw [s.fst_point, h₂, s.fst_fst, h₁, t.snd_fst, s.fst_base]
    · rw [s.snd_point, s.snd_fst, s.snd_base]
  exists_fst_snd x y := by
    refine ⟨s.point (t.point x y) y, ?_, ?_⟩
    · rw [h₁, s.fst_point, ← h₁, t.fst_point]
    · apply s.ext_point
      · rw [s.fst_point, s.fst_point, h₂, s.fst_point, ← h₂, t.snd_point]
      · rw [s.snd_point, s.snd_point, s.snd_point]

@[simp] lemma meet_fst (s t : L2Splitting X o) (h₁ h₂) (z : X) :
    (s.meet t h₁ h₂).fst z = s.fst (t.fst z) := rfl

/-! ### The Boolean algebra of splittings of a bounded space -/

omit [MetricSpace X] in
private lemma one_sub_one_sub_mul_one_sub {R : Type*} [Ring R] (a b : R) :
    1 - (1 - a) * (1 - b) = a + b - a * b := by
  noncomm_ring

section Bounded

open scoped IsMulCommutative

variable [BoundedSpace X]

lemma fst_comp_fst_comm' (s t : L2Splitting X o) (z : X) : s.fst (t.fst z) = t.fst (s.fst z) :=
  fst_comp_fst_comm BoundedSpace.bounded_univ s t z

lemma fst_comp_snd_comm (s t : L2Splitting X o) (z : X) : s.fst (t.snd z) = t.snd (s.fst z) :=
  fst_comp_fst_comm BoundedSpace.bounded_univ s t.swap z

noncomputable instance : Min (L2Splitting X o) where
  min s t := s.meet t (fst_comp_fst_comm' s t) (fst_comp_snd_comm s t)

noncomputable instance : Max (L2Splitting X o) where
  max s t := (sᶜ ⊓ tᶜ)ᶜ

noncomputable instance : SDiff (L2Splitting X o) where
  sdiff s t := s ⊓ tᶜ

noncomputable instance : HImp (L2Splitting X o) where
  himp s t := t ⊔ sᶜ

@[simp] lemma inf_fst (s t : L2Splitting X o) (z : X) : (s ⊓ t).fst z = s.fst (t.fst z) := rfl

lemma sup_def (s t : L2Splitting X o) : s ⊔ t = (sᶜ ⊓ tᶜ)ᶜ := rfl

lemma pullback_inf (s t : L2Splitting X o) : (s ⊓ t).pullback = s.pullback * t.pullback := by
  ext f z
  rw [pullback_mul_apply, ← fst_comp_fst_comm' s t]
  rfl

lemma pullback_commute (s t : L2Splitting X o) :
    s.pullback * t.pullback = t.pullback * s.pullback := by
  ext f z
  rw [pullback_mul_apply, pullback_mul_apply, fst_comp_fst_comm' s t]

lemma pullback_sup (s t : L2Splitting X o) :
    (s ⊔ t).pullback = s.pullback + t.pullback - s.pullback * t.pullback := by
  rw [sup_def, pullback_compl, pullback_inf, pullback_compl, pullback_compl]
  exact one_sub_one_sub_mul_one_sub (R := Module.End ℝ (sqDistKernelSpan o)) _ _

/-- The commutative ring generated by the pull-backs of all splittings. -/
noncomputable abbrev pullbackRing (X : Type*) [MetricSpace X] (o : X) :
    Subring (Module.End ℝ (sqDistKernelSpan o)) :=
  Subring.closure (Set.range fun s : L2Splitting X o ↦ s.pullback)

instance : IsMulCommutative (pullbackRing X o) :=
  Subring.isMulCommutative_closure (by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact pullback_commute s t)

/-- The pull-back as an idempotent of the commutative ring `pullbackRing X o`. -/
noncomputable def toIdem (s : L2Splitting X o) : {a : pullbackRing X o // IsIdempotentElem a} :=
  ⟨⟨s.pullback, Subring.subset_closure ⟨s, rfl⟩⟩, Subtype.ext s.pullback_idem⟩

lemma toIdem_injective : Function.Injective (toIdem : L2Splitting X o → _) := by
  intro s t h
  exact pullback_injective (congrArg (fun a ↦ ((a.1 : pullbackRing X o) :
    Module.End ℝ (sqDistKernelSpan o))) h)

lemma toIdem_inf (s t : L2Splitting X o) : toIdem (s ⊓ t) = toIdem s ⊓ toIdem t :=
  Subtype.ext <| Subtype.ext <| pullback_inf s t

lemma toIdem_compl (s : L2Splitting X o) : toIdem sᶜ = (toIdem s)ᶜ :=
  Subtype.ext <| Subtype.ext <| pullback_compl s

lemma toIdem_sup (s t : L2Splitting X o) : toIdem (s ⊔ t) = toIdem s ⊔ toIdem t := by
  rw [sup_def, toIdem_compl, toIdem_inf, toIdem_compl, toIdem_compl, compl_inf, compl_compl,
    compl_compl]

lemma toIdem_top : toIdem (⊤ : L2Splitting X o) = ⊤ :=
  Subtype.ext <| Subtype.ext pullback_top

lemma toIdem_bot : toIdem (⊥ : L2Splitting X o) = ⊥ :=
  Subtype.ext <| Subtype.ext pullback_bot

lemma inf_eq_left_iff {s t : L2Splitting X o} : s ⊓ t = s ↔ s ≤ t := by
  constructor
  · intro h x
    rw [← fst_comp_fst_comm' s t, ← inf_fst, h]
  · intro h
    ext x
    rw [inf_fst, fst_comp_fst_comm' s t, h]

lemma toIdem_le {s t : L2Splitting X o} : toIdem s ≤ toIdem t ↔ s ≤ t := by
  rw [← inf_eq_left, ← toIdem_inf, toIdem_injective.eq_iff, inf_eq_left_iff]

/-- The `ℓ²`-splittings of a bounded metric space at a base point form a Boolean algebra
(Lytchak, Subsection 6.1). -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (L2Splitting X o) :=
  toIdem_injective.booleanAlgebra toIdem toIdem_le
    (by intro s t; rw [lt_iff_le_not_ge, toIdem_le, toIdem_le]; rfl)
    toIdem_sup toIdem_inf toIdem_top toIdem_bot toIdem_compl
    (fun s t ↦ by
      change toIdem (s ⊓ tᶜ) = _
      rw [toIdem_inf, toIdem_compl, sdiff_eq])
    (fun s t ↦ by
      change toIdem (t ⊔ sᶜ) = _
      rw [toIdem_sup, toIdem_compl, himp_eq])

lemma le_iff {s t : L2Splitting X o} : s ≤ t ↔ ∀ x, s.fst (t.fst x) = s.fst x := by
  rw [le_def]
  simp only [fst_comp_fst_comm' s t]

/-- The first fibre of `s ⊓ t` is the intersection of the first fibres (Lytchak, Lemma 2.1). -/
lemma range_inf (s t : L2Splitting X o) :
    Set.range (s ⊓ t).fst = Set.range s.fst ∩ Set.range t.fst := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨s.fst x, by rw [inf_fst, fst_comp_fst_comm' s t]⟩⟩
  · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨s.fst x, ?_⟩
    rw [inf_fst, ← hy, t.fst_fst, hy, s.fst_fst]

lemma disjoint_iff {s t : L2Splitting X o} : Disjoint s t ↔ ∀ x, s.fst (t.fst x) = o := by
  rw [_root_.disjoint_iff]
  constructor
  · intro h x
    exact congrArg (fun u : L2Splitting X o ↦ u.fst x) h
  · intro h
    ext x
    exact h x

lemma snd_comp_snd_comm (s t : L2Splitting X o) (z : X) : s.snd (t.snd z) = t.snd (s.snd z) :=
  fst_comp_fst_comm BoundedSpace.bounded_univ s.swap t.swap z

lemma sup_fst (s t : L2Splitting X o) (z : X) : (s ⊔ t).fst z = (sᶜ ⊓ tᶜ).snd z := rfl

/-- The first projection of the join of two disjoint splittings records both first
coordinates: squared distances add up. -/
lemma dist_sq_sup_fst_of_disjoint {s t : L2Splitting X o} (h : Disjoint s t) (x y : X) :
    dist ((s ⊔ t).fst x) ((s ⊔ t).fst y) ^ 2 =
      dist (s.fst x) (s.fst y) ^ 2 + dist (t.fst x) (t.fst y) ^ 2 := by
  have hd := disjoint_iff.mp h
  -- `t.fst x` lies in the second fibre of `s`
  have hts : ∀ z, t.fst (s.snd z) = t.fst z := fun z ↦ by
    rw [fst_comp_snd_comm t s]
    exact s.swap.fst_eq_self_iff.mpr (hd z)
  have hu : ∀ z, (sᶜ ⊓ tᶜ).fst z = t.snd (s.snd z) := fun z ↦ by
    rw [inf_fst, compl_fst, compl_fst, snd_comp_snd_comm]
  have h1 := (sᶜ ⊓ tᶜ).dist_sq x y
  have h2 := s.dist_sq x y
  have h3 := t.dist_sq (s.snd x) (s.snd y)
  rw [hts, hts] at h3
  rw [hu, hu] at h1
  rw [sup_fst, sup_fst]
  linarith

/-- The squared distance to the base point is additive on disjoint splittings. -/
lemma dist_sup_fst_base_sq_of_disjoint {s t : L2Splitting X o} (h : Disjoint s t) (x : X) :
    dist ((s ⊔ t).fst x) o ^ 2 = dist (s.fst x) o ^ 2 + dist (t.fst x) o ^ 2 := by
  simpa using dist_sq_sup_fst_of_disjoint h x o

end Bounded

end Metric.L2Splitting
