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

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Jordan decomposition of functionals on `C(K, ℝ)`

For a compact space `K` and a bounded functional `φ` on `C(K, ℝ)`, `ContinuousMap.posSup φ f` is
`sup {φ g | 0 ≤ g ≤ f}`. On the positive cone it is additive (`ContinuousMap.posSup_add`): it is
subadditive (`ContinuousMap.posSup_add_le`, by the Riesz decomposition
`sub_inf_mem_Icc_of_mem_Icc_add`: `g ≤ f₁ + f₂` splits as `g ⊓ f₁ + (g - g ⊓ f₁)`) and
superadditive (`ContinuousMap.add_posSup_le`). It is also positively homogeneous, so
`ContinuousMap.jordanPos φ f = posSup φ f⁺ - posSup φ f⁻` is a linear functional. It is positive
(`ContinuousMap.jordanPos_nonneg`) and dominates `φ` on the positive cone
(`ContinuousMap.apply_le_jordanPos`), so `φ = jordanPos φ - (jordanPos φ - φ)` is a difference of
positive functionals.
-/

@[expose] public section

open Set

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (φ : StrongDual ℝ C(K, ℝ))

/-- The positive part of a functional on the positive cone: `f ↦ sup {φ g | 0 ≤ g ≤ f}`. -/
noncomputable def posSup (f : C(K, ℝ)) : ℝ := sSup (φ '' Icc 0 f)

variable {φ}

omit [CompactSpace K] in
private theorem smul_nonneg_aux {c : ℝ} (hc : 0 ≤ c) {f : C(K, ℝ)} (hf : 0 ≤ f) : 0 ≤ c • f :=
  le_def.2 fun x => by simpa using mul_nonneg hc (by simpa using le_def.1 hf x)

omit [CompactSpace K] in
private theorem smul_le_smul_aux {c : ℝ} (hc : 0 ≤ c) {f g : C(K, ℝ)} (h : f ≤ g) :
    c • f ≤ c • g :=
  le_def.2 fun x => by simpa using mul_le_mul_of_nonneg_left (le_def.1 h x) hc

/-- A function in the order interval `[0, f]` has norm at most `‖f‖`. -/
theorem norm_le_of_mem_Icc {f g : C(K, ℝ)} (hg : g ∈ Icc 0 f) : ‖g‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
    rw [Real.norm_of_nonneg (by simpa using le_def.1 hg.1 x)]
    exact (le_def.1 hg.2 x).trans ((le_abs_self _).trans (f.norm_coe_le_norm x))

/-- The values of `φ` on the order interval `[0, f]` are bounded above (by `‖φ‖ * ‖f‖`). -/
theorem bddAbove_image_Icc (f : C(K, ℝ)) : BddAbove (φ '' Icc 0 f) :=
  ⟨‖φ‖ * ‖f‖, by
    rintro - ⟨g, hg, rfl⟩
    exact (le_abs_self _).trans ((φ.le_opNorm g).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_mem_Icc hg) (norm_nonneg _)))⟩

/-- `posSup φ f` bounds `φ` on the order interval `[0, f]`. -/
theorem le_posSup {f g : C(K, ℝ)} (hg : g ∈ Icc 0 f) : φ g ≤ posSup φ f :=
  le_csSup (bddAbove_image_Icc f) ⟨g, hg, rfl⟩

omit [CompactSpace K] in
/-- `posSup φ f` is the least upper bound of `φ` on the order interval `[0, f]`. -/
theorem posSup_le {f : C(K, ℝ)} (hf : 0 ≤ f) {c : ℝ} (h : ∀ g ∈ Icc 0 f, φ g ≤ c) :
    posSup φ f ≤ c :=
  csSup_le ⟨φ 0, 0, ⟨le_rfl, hf⟩, rfl⟩ (by rintro - ⟨g, hg, rfl⟩; exact h g hg)

/-- `posSup φ f ≥ φ 0 = 0` for `f ≥ 0`. -/
theorem posSup_nonneg {f : C(K, ℝ)} (hf : 0 ≤ f) : 0 ≤ posSup φ f := by
  simpa using le_posSup (φ := φ) ⟨le_rfl, hf⟩

/-- `φ f ≤ posSup φ f` for `f ≥ 0`. -/
theorem le_posSup_self {f : C(K, ℝ)} (hf : 0 ≤ f) : φ f ≤ posSup φ f :=
  le_posSup ⟨hf, le_rfl⟩

/-- **Riesz decomposition** in a lattice-ordered group: if `0 ≤ g ≤ a + b` and `0 ≤ b`, then
`g - g ⊓ a ∈ [0, b]`, so that `g = g ⊓ a + (g - g ⊓ a)` splits `g` along `a + b`. -/
theorem _root_.sub_inf_mem_Icc_of_mem_Icc_add {α : Type*} [AddCommGroup α] [Lattice α]
    [IsOrderedAddMonoid α] {a b g : α} (hb : 0 ≤ b) (hg : g ∈ Icc 0 (a + b)) :
    g - g ⊓ a ∈ Icc 0 b := by
  refine ⟨sub_nonneg.2 inf_le_left, sub_le_iff_le_add'.2 ?_⟩
  rw [inf_add]
  exact le_inf (le_add_of_nonneg_right hb) hg.2

/-- `posSup φ` is subadditive on the positive cone. -/
theorem posSup_add_le {f₁ f₂ : C(K, ℝ)} (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) :
    posSup φ (f₁ + f₂) ≤ posSup φ f₁ + posSup φ f₂ := by
  refine posSup_le (add_nonneg h₁ h₂) fun g hg => ?_
  have hsplit : φ g = φ (g ⊓ f₁) + φ (g - g ⊓ f₁) := by rw [← map_add]; simp
  rw [hsplit]
  exact add_le_add (le_posSup ⟨le_inf hg.1 h₁, inf_le_right⟩)
    (le_posSup (sub_inf_mem_Icc_of_mem_Icc_add h₂ hg))

/-- `posSup φ` is superadditive on the positive cone. -/
theorem add_posSup_le {f₁ f₂ : C(K, ℝ)} (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) :
    posSup φ f₁ + posSup φ f₂ ≤ posSup φ (f₁ + f₂) := by
  rw [← le_sub_iff_add_le]
  refine posSup_le h₁ fun g₁ hg₁ => le_sub_comm.1 (posSup_le h₂ fun g₂ hg₂ => ?_)
  rw [le_sub_iff_add_le', ← map_add]
  exact le_posSup ⟨add_nonneg hg₁.1 hg₂.1, add_le_add hg₁.2 hg₂.2⟩

/-- `posSup φ` is additive on the positive cone (Riesz decomposition of `[0, f₁ + f₂]`). -/
theorem posSup_add {f₁ f₂ : C(K, ℝ)} (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) :
    posSup φ (f₁ + f₂) = posSup φ f₁ + posSup φ f₂ :=
  le_antisymm (posSup_add_le h₁ h₂) (add_posSup_le h₁ h₂)

/-- `posSup φ 0 = 0`. -/
theorem posSup_zero : posSup φ 0 = 0 :=
  le_antisymm (posSup_le le_rfl fun g hg => by rw [le_antisymm hg.2 hg.1]; simp)
    (posSup_nonneg le_rfl)

/-- `posSup φ` is positively homogeneous on the positive cone. -/
theorem posSup_smul {c : ℝ} (hc : 0 ≤ c) {f : C(K, ℝ)} (hf : 0 ≤ f) :
    posSup φ (c • f) = c * posSup φ f := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [posSup_zero]
  apply le_antisymm
  · refine posSup_le (smul_nonneg_aux hc.le hf) fun g hg => ?_
    have hg' : c⁻¹ • g ∈ Icc 0 f := by
      refine ⟨smul_nonneg_aux (inv_nonneg.2 hc.le) hg.1, le_def.2 fun x => ?_⟩
      have := le_def.1 hg.2 x
      simp only [coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [inv_mul_le_iff₀ hc]; exact this
    have := le_posSup (φ := φ) hg'
    rw [map_smul, smul_eq_mul] at this
    have h2 : φ g = c * (c⁻¹ * φ g) := by field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_left this hc.le
  · rw [← le_div_iff₀' hc]
    refine posSup_le hf fun g hg => ?_
    rw [le_div_iff₀' hc]
    have := le_posSup (φ := φ) (f := c • f) (g := c • g)
      ⟨smul_nonneg_aux hc.le hg.1, smul_le_smul_aux hc.le hg.2⟩
    rwa [map_smul, smul_eq_mul] at this

/-- `posSup φ` respects equal differences of nonnegative functions: from `a - b = c - d` it
follows that `posSup φ a - posSup φ b = posSup φ c - posSup φ d`. -/
theorem posSup_sub_posSup_eq_of_sub_eq {a b c d : C(K, ℝ)} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d)
    (h : a - b = c - d) : posSup φ a - posSup φ b = posSup φ c - posSup φ d := by
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  rw [← posSup_add ha hd, ← posSup_add hc hb, h]

variable (φ) in
/-- The positive part `φ⁺` of a functional on `C(K, ℝ)`: `φ⁺ f = posSup φ f⁺ - posSup φ f⁻`. -/
noncomputable def jordanPos : C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := posSup φ f⁺ - posSup φ f⁻
  map_add' f g := by
    rw [posSup_sub_posSup_eq_of_sub_eq (posPart_nonneg _) (negPart_nonneg _)
      (add_nonneg (posPart_nonneg f) (posPart_nonneg g))
      (add_nonneg (negPart_nonneg f) (negPart_nonneg g))
      (by rw [posPart_sub_negPart, add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart]),
      posSup_add (posPart_nonneg _) (posPart_nonneg _),
      posSup_add (negPart_nonneg _) (negPart_nonneg _)]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rcases le_total 0 c with hc | hc
    · rw [posSup_sub_posSup_eq_of_sub_eq (posPart_nonneg _) (negPart_nonneg _)
        (smul_nonneg_aux hc (posPart_nonneg f)) (smul_nonneg_aux hc (negPart_nonneg f))
        (by rw [posPart_sub_negPart, ← smul_sub, posPart_sub_negPart]),
        posSup_smul hc (posPart_nonneg _), posSup_smul hc (negPart_nonneg _)]
      ring
    · have hc' : 0 ≤ -c := neg_nonneg.2 hc
      rw [posSup_sub_posSup_eq_of_sub_eq (posPart_nonneg _) (negPart_nonneg _)
        (smul_nonneg_aux hc' (negPart_nonneg f)) (smul_nonneg_aux hc' (posPart_nonneg f))
        (by rw [posPart_sub_negPart, ← smul_sub, neg_smul, ← smul_neg, neg_sub,
              posPart_sub_negPart]),
        posSup_smul hc' (posPart_nonneg _), posSup_smul hc' (negPart_nonneg _)]
      ring

/-- On the positive cone `jordanPos φ` agrees with `posSup φ`. -/
theorem jordanPos_eq_posSup {f : C(K, ℝ)} (hf : 0 ≤ f) : jordanPos φ f = posSup φ f := by
  change posSup φ f⁺ - posSup φ f⁻ = _
  rw [posPart_eq_self.2 hf, negPart_eq_zero.2 hf, posSup_zero, sub_zero]

/-- `jordanPos φ` is a positive functional. -/
theorem jordanPos_nonneg {f : C(K, ℝ)} (hf : 0 ≤ f) : 0 ≤ jordanPos φ f := by
  rw [jordanPos_eq_posSup hf]; exact posSup_nonneg hf

/-- `jordanPos φ` dominates `φ` on the positive cone. -/
theorem apply_le_jordanPos {f : C(K, ℝ)} (hf : 0 ≤ f) : φ f ≤ jordanPos φ f := by
  rw [jordanPos_eq_posSup hf]; exact le_posSup_self hf

end ContinuousMap
