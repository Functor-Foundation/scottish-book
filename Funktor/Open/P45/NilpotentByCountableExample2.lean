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
import Funktor.Open.P45.NilpotentByCountableExample
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Scottish Book Problem 45 for nilpotent-by-countable groups: a witness that is new for `n = 3`

The witness of `NilpotentByCountableExample.exists_example` has small open normal subgroups, so for
three homomorphisms it is also covered by the variants `three_borel`, `three_baire_restricted` and
`three_baire_continuum` of Problem 45. This file gives a witness without small open subgroups.

For a real normed space `X` let `Dih X` be the group of the maps `x ↦ ε x + a` of `X`, where
`a ∈ X` and `ε = ±1`; as a set it is `X × {±1}`, with the product
`(a, ε) (b, δ) = (a + ε b, ε δ)` and with the product metric. If `X` is a non-separable Banach
space, then `Dih X` is a complete metric group, the translations form an abelian normal subgroup
of index two, and `Dih X` is not separable, not nilpotent (its centre is trivial), and the
neighbourhood `{(a, ε) | ‖a‖ < 1}` of the identity contains no open subgroup (an open subgroup
contains all the translations, because `X` is connected). The theorem `exists_example` states the
existence of a complete metric group with a nilpotent normal subgroup of countable index that is
not separable, not nilpotent, and in which some neighbourhood of the identity contains no open
normal subgroup (the stronger facts above are lemmas `Dih.…` of this file, not part of that
statement); its witness has `X = ℓ^∞(ℝ)`.

So the hypotheses on the group in `scottish_book_45.variants.nilpotent_by_countable`,
`nilpotent_by_countable_borel` and `nilpotent_by_countable_baire_restricted` are satisfied by a
group to which none of the following applies: the separable case, the nilpotent case, and the case
of small open normal subgroups. The variant `nilpotent_by_countable_baire_continuum` does not apply
to this witness: `ℓ^∞(ℝ)` has more than continuum many elements (this is not formalized). For that
variant the space of the bounded real sequences is taken instead, in the file
`NilpotentByCountableExample3`.

Not reviewed by a human.
-/

namespace Funktor.Open.P45.NilpotentByCountableExample2

open Set Topology TopologicalSpace

/-- A metric on the two-element group `ℤˣ` compatible with its (discrete) topology. -/
noncomputable local instance : MetricSpace ℤˣ := TopologicalSpace.metrizableSpaceMetric ℤˣ

/-- The group of the maps `x ↦ ε x + a` of an additive group `X`, where `a : X` and `ε = ±1`: the
pair `(a, ε)` stands for the map `x ↦ ε x + a`. -/
def Dih (X : Type*) : Type _ := X × ℤˣ

namespace Dih

section Group

variable {X : Type*}

/-- The translation part of an element. -/
def left (p : Dih X) : X := Prod.fst p

/-- The sign of an element. -/
def sign (p : Dih X) : ℤˣ := Prod.snd p

/-- The element `x ↦ ε x + a`. -/
def mk (a : X) (ε : ℤˣ) : Dih X := (a, ε)

@[simp] theorem left_mk (a : X) (ε : ℤˣ) : (mk a ε).left = a := rfl

@[simp] theorem sign_mk (a : X) (ε : ℤˣ) : (mk a ε).sign = ε := rfl

@[ext] theorem ext {p q : Dih X} (h₁ : p.left = q.left) (h₂ : p.sign = q.sign) : p = q :=
  Prod.ext h₁ h₂

variable [AddCommGroup X]

instance : Mul (Dih X) := ⟨fun p q => mk (p.left + p.sign • q.left) (p.sign * q.sign)⟩

instance : One (Dih X) := ⟨mk 0 1⟩

instance : Inv (Dih X) := ⟨fun p => mk (-(p.sign⁻¹ • p.left)) p.sign⁻¹⟩

@[simp] theorem left_mul (p q : Dih X) : (p * q).left = p.left + p.sign • q.left := rfl

@[simp] theorem sign_mul (p q : Dih X) : (p * q).sign = p.sign * q.sign := rfl

@[simp] theorem left_one : (1 : Dih X).left = 0 := rfl

@[simp] theorem sign_one : (1 : Dih X).sign = 1 := rfl

@[simp] theorem left_inv (p : Dih X) : p⁻¹.left = -(p.sign⁻¹ • p.left) := rfl

@[simp] theorem sign_inv (p : Dih X) : p⁻¹.sign = p.sign⁻¹ := rfl

instance : Group (Dih X) where
  mul_assoc p q r := by
    ext
    · simp [smul_add, mul_smul, add_assoc]
    · simp [mul_assoc]
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

/-- The sign, as a homomorphism. Its kernel is the group of translations. -/
def signHom : Dih X →* ℤˣ where
  toFun := sign
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem signHom_apply (p : Dih X) : signHom p = p.sign := rfl

/-- The group of translations is abelian, so it is nilpotent. -/
theorem isNilpotent_ker_signHom : Group.IsNilpotent (signHom (X := X)).ker := by
  have hc : ∀ p q : (signHom (X := X)).ker, p * q = q * p := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    rw [MonoidHom.mem_ker, signHom_apply] at hp hq
    refine Subtype.ext (Dih.ext ?_ ?_)
    · simp [hp, hq, add_comm]
    · simp [hp, hq]
  let _ : CommGroup (signHom (X := X)).ker := { (inferInstance : Group _) with mul_comm := hc }
  exact CommGroup.isNilpotent

/-- The group of translations has countable (in fact finite) index. -/
theorem countable_quotient_ker_signHom : Countable (Dih X ⧸ (signHom (X := X)).ker) :=
  (QuotientGroup.quotientKerEquivRange (signHom (X := X))).injective.countable

/-- If `X` has an element `b` with `b + b ≠ 0` and no nonzero element `a` with `a + a = 0`, then the
centre of `Dih X` is trivial. -/
theorem center_eq_bot {b : X} (hb : b + b ≠ 0) (h2 : ∀ a : X, a + a = 0 → a = 0) :
    Subgroup.center (Dih X) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Subgroup.mem_center_iff] at hp
  -- commuting with the reflection `x ↦ -x` forces the translation part to be zero
  have h1 : -p.left = p.left := by
    have := congrArg left (hp (mk 0 (-1)))
    simpa only [left_mul, left_mk, sign_mk, smul_zero, add_zero, zero_add, Units.neg_smul,
      one_smul] using this
  have hl : p.left = 0 := h2 _ (eq_neg_iff_add_eq_zero.1 h1.symm)
  -- commuting with the translation by `b` forces the sign to be one
  have h3 : b = p.sign • b := by
    have := congrArg left (hp (mk b 1))
    simpa only [left_mul, left_mk, sign_mk, one_smul, hl, smul_zero, add_zero, zero_add]
      using this
  have hs : p.sign = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h
    · exact h
    · rw [h, Units.neg_smul, one_smul] at h3
      exact absurd (eq_neg_iff_add_eq_zero.1 h3) hb
  rw [Subgroup.mem_bot]
  exact Dih.ext hl hs

/-- If `X` has an element `b` with `b + b ≠ 0` and no element of order two, then `Dih X` is not
nilpotent. -/
theorem not_isNilpotent {b : X} (hb : b + b ≠ 0) (h2 : ∀ a : X, a + a = 0 → a = 0) :
    ¬ Group.IsNilpotent (Dih X) := fun _ => by
  have : Nontrivial (Dih X) := ⟨⟨mk b 1, 1, fun h => hb (by
    have := congrArg left h
    simp only [left_mk, left_one] at this
    simp [this])⟩⟩
  exact Group.IsNilpotent.center_ne_bot (G := Dih X) (center_eq_bot hb h2)

end Group

section Topology

variable {X : Type*} [NormedAddCommGroup X]

noncomputable instance : MetricSpace (Dih X) := inferInstanceAs (MetricSpace (X × ℤˣ))

instance [CompleteSpace X] : CompleteSpace (Dih X) := inferInstanceAs (CompleteSpace (X × ℤˣ))

theorem continuous_left : Continuous (left : Dih X → X) := continuous_fst

theorem continuous_sign : Continuous (sign : Dih X → ℤˣ) := continuous_snd

theorem continuous_mk {Y : Type*} [TopologicalSpace Y] {f : Y → X} {g : Y → ℤˣ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => mk (f y) (g y) :=
  hf.prodMk hg

instance : IsTopologicalGroup (Dih X) where
  continuous_mul := continuous_mk
    ((continuous_left.comp continuous_fst).add
      ((continuous_sign.comp continuous_fst).smul (continuous_left.comp continuous_snd)))
    ((continuous_sign.comp continuous_fst).mul (continuous_sign.comp continuous_snd))
  continuous_inv := continuous_mk
    (continuous_sign.inv.smul continuous_left).neg continuous_sign.inv

/-- `Dih X` is not separable when `X` is not. -/
theorem not_separableSpace (hX : ¬ SeparableSpace X) : ¬ SeparableSpace (Dih X) := fun _ =>
  have hs : Function.Surjective (left : Dih X → X) := fun a => ⟨mk a 1, rfl⟩
  hX (hs.denseRange.separableSpace continuous_left)

/-- In `Dih X`, for a nontrivial real normed space `X`, the set of elements whose translation
part has norm less than one is a neighbourhood of the identity that contains no open subgroup:
an open subgroup contains all the translations, because `X` is connected. -/
theorem exists_nhds_one_forall_subgroup [NormedSpace ℝ X] [Nontrivial X] :
    ∃ O ∈ 𝓝 (1 : Dih X), ∀ M : Subgroup (Dih X), IsOpen (M : Set (Dih X)) →
      ¬ (M : Set (Dih X)) ⊆ O := by
  refine ⟨left ⁻¹' Metric.ball (0 : X) 1,
    (Metric.isOpen_ball.preimage continuous_left).mem_nhds (by simp), fun M hM hsub => ?_⟩
  have hi : Continuous fun a : X => mk a 1 := continuous_mk continuous_id continuous_const
  have hclopen : IsClopen ((fun a : X => mk a 1) ⁻¹' (M : Set (Dih X))) :=
    ⟨(M.isClosed_of_isOpen hM).preimage hi, hM.preimage hi⟩
  have huniv := hclopen.eq_univ ⟨0, M.one_mem⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  have hmem : mk ((‖a‖⁻¹ : ℝ) • a) 1 ∈ (M : Set (Dih X)) := by
    have : ((‖a‖⁻¹ : ℝ) • a) ∈ (fun a : X => mk a 1) ⁻¹' (M : Set (Dih X)) := by
      rw [huniv]
      exact mem_univ _
    exact this
  have := hsub hmem
  rw [mem_preimage, left_mk, mem_ball_zero_iff, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)] at this
  exact lt_irrefl _ this

end Topology

end Dih

/-- The space of bounded real functions on the reals with the supremum norm is not separable: the
indicators of the points are at mutual distance at least one. -/
theorem not_separableSpace_lp : ¬ SeparableSpace (lp (fun _ : ℝ => ℝ) ⊤) := by
  classical
  intro _
  have hd : ∀ i j : ℝ, i ≠ j →
      1 ≤ dist (lp.single (E := fun _ : ℝ => ℝ) ⊤ i (1 : ℝ)) (lp.single ⊤ j (1 : ℝ)) := by
    intro i j hij
    rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm (E := fun _ : ℝ => ℝ) ENNReal.top_ne_zero
      (lp.single ⊤ i (1 : ℝ) - lp.single ⊤ j (1 : ℝ)) i
    rwa [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, lp.single_apply_ne _ _ _ hij, sub_zero,
      norm_one] at h
  have hc : Countable ℝ := Pairwise.countable_of_isOpen_disjoint
    (s := fun i : ℝ => Metric.ball (lp.single (E := fun _ : ℝ => ℝ) ⊤ i (1 : ℝ)) (1 / 2))
    (fun i j hij => by
      refine Metric.ball_disjoint_ball ?_
      have := hd i j hij
      linarith)
    (fun _ => Metric.isOpen_ball) (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  exact not_countable hc

/-- There is a complete metric group with a nilpotent normal subgroup of countable index which is
neither separable nor nilpotent and in which some neighbourhood of the identity contains no open
normal subgroup (the statement records only this; the proof shows that this neighbourhood contains
no open subgroup at all, `Dih.exists_nhds_one_forall_subgroup`). The witness is the group of the
maps `x ↦ ±x + a` of the Banach space `ℓ^∞(ℝ)`, with the subgroup of translations (abelian, of
index two; this is not part of the statement). So the hypotheses on the group in
`scottish_book_45.variants.nilpotent_by_countable`, `nilpotent_by_countable_borel` and
`nilpotent_by_countable_baire_restricted` are satisfied by a group to which neither the separable
case, nor the nilpotent case, nor the case of small open normal subgroups of Problem 45 applies.
The witness has more than continuum many elements (not formalized), so it is not an example for
`nilpotent_by_countable_baire_continuum`; for an example see `NilpotentByCountableExample3`. -/
theorem exists_example : ∃ (K : Type) (_ : Group K) (_ : MetricSpace K) (_ : IsTopologicalGroup K)
    (_ : CompleteSpace K) (N : Subgroup K), N.Normal ∧ Group.IsNilpotent N ∧ Countable (K ⧸ N) ∧
      ¬ SeparableSpace K ∧ ¬ Group.IsNilpotent K ∧
      ¬ ∀ O ∈ nhds (1 : K), ∃ M : Subgroup K, M.Normal ∧ IsOpen (M : Set K) ∧ (M : Set K) ⊆ O := by
  classical
  let X : Type := lp (fun _ : ℝ => ℝ) ⊤
  have hne : lp.single (E := fun _ : ℝ => ℝ) ⊤ (0 : ℝ) (1 : ℝ) ≠ 0 := fun h => by
    have := congrArg (fun f : lp (fun _ : ℝ => ℝ) ⊤ => f 0) h
    simp at this
  have : Nontrivial X := ⟨⟨_, _, hne⟩⟩
  have h2 : ∀ a : X, a + a = 0 → a = 0 := fun a ha => by
    rw [← two_smul ℝ a] at ha
    exact (smul_eq_zero.1 ha).resolve_left two_ne_zero
  have hb : lp.single (E := fun _ : ℝ => ℝ) ⊤ (0 : ℝ) (1 : ℝ) +
      lp.single (E := fun _ : ℝ => ℝ) ⊤ (0 : ℝ) (1 : ℝ) ≠ 0 := fun h => hne (h2 _ h)
  refine ⟨Dih X, inferInstance, inferInstance, inferInstance, inferInstance,
    (Dih.signHom (X := X)).ker, inferInstance, Dih.isNilpotent_ker_signHom,
    Dih.countable_quotient_ker_signHom, Dih.not_separableSpace not_separableSpace_lp,
    Dih.not_isNilpotent hb h2, fun h => ?_⟩
  obtain ⟨O, hO, hOM⟩ := Dih.exists_nhds_one_forall_subgroup (X := X)
  obtain ⟨M, -, hM, hMO⟩ := h O hO
  exact hOM M hM hMO

end Funktor.Open.P45.NilpotentByCountableExample2
