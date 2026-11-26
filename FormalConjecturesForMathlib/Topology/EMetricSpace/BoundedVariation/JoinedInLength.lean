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

public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Points joined in a set by a curve of bounded length

`JoinedInLength C a b L` says that `a` and `b` are joined in `C` by a curve `[0, 1] → C` of length
(variation) at most `L`. This is a quantitative version of `JoinedIn`.

## Main statements

* `JoinedInLength.refl`, `JoinedInLength.symm`, `JoinedInLength.trans`: lengths add under
  concatenation. The proof of `trans` glues two arcs with `JoinedInLength.of_Icc_union` after an
  affine reparametrization
  (`JoinedInLength.continuousOn_mapsTo_eVariationOn_of_eqOn_comp_affine`).
* `JoinedInLength.of_lipschitzOnWith`: a `K`-Lipschitz curve on `[0, 1]` has length at most `K`.
-/

@[expose] public section

open Set ENNReal NNReal

variable {E : Type*} [PseudoEMetricSpace E]

/-- `a` and `b` are joined in `C` by a curve `γ : [0, 1] → C` of length at most `L`. -/
def JoinedInLength (C : Set E) (a b : E) (L : ℝ≥0∞) : Prop :=
  ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
    MapsTo γ (Icc 0 1) C ∧ eVariationOn γ (Icc 0 1) ≤ L

namespace JoinedInLength

variable {C C' : Set E} {a b c : E} {L L' : ℝ≥0∞}

theorem mono (h : JoinedInLength C a b L) (hL : L ≤ L') : JoinedInLength C a b L' := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨γ, h1, h2, h3, h4, h5.trans hL⟩

theorem mono_set (h : JoinedInLength C a b L) (hC : C ⊆ C') : JoinedInLength C' a b L := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨γ, h1, h2, h3, h4.mono_right hC, h5⟩

theorem refl (ha : a ∈ C) : JoinedInLength C a a 0 :=
  ⟨fun _ ↦ a, continuousOn_const, rfl, rfl, fun _ _ ↦ ha,
    (eVariationOn.constant_on (by simp)).le⟩

theorem symm (h : JoinedInLength C a b L) : JoinedInLength C b a L := by
  obtain ⟨γ, hc, h0, h1, hm, hv⟩ := h
  have hmap : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := by
    intro t ⟨h0, h1⟩; constructor <;> linarith
  refine ⟨γ ∘ (fun t ↦ 1 - t), hc.comp (by fun_prop) hmap, by simp [h1], by simp [h0],
    hm.comp hmap, ?_⟩
  rw [eVariationOn.comp_eq_of_antitoneOn γ _ (fun x _ y _ hxy ↦ by linarith)]
  have : (fun t : ℝ ↦ 1 - t) '' Icc 0 1 = Icc 0 1 := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩; exact hmap hs
    · intro ht; exact ⟨1 - t, hmap ht, by ring⟩
  rwa [this]

/-- An increasing affine reparametrization `t ↦ k * t + l` sending `[c, d]` onto `[0, 1]`
preserves continuity, the range and the variation: if `g = γ ∘ (k * · + l)` on `[c, d]`, then `g`
is continuous on `[c, d]`, maps it into `C` and has the same variation as `γ` on `[0, 1]`. -/
theorem continuousOn_mapsTo_eVariationOn_of_eqOn_comp_affine {γ g : ℝ → E} {k l c d : ℝ}
    (hk : 0 < k) (hc : k * c + l = 0) (hd : k * d + l = 1) (hγ : ContinuousOn γ (Icc 0 1))
    (hγC : MapsTo γ (Icc 0 1) C) (hg : EqOn g (γ ∘ (k * · + l)) (Icc c d)) :
    ContinuousOn g (Icc c d) ∧ MapsTo g (Icc c d) C ∧
      eVariationOn g (Icc c d) = eVariationOn γ (Icc 0 1) := by
  have him : (k * · + l) '' Icc c d = Icc 0 1 := by rw [image_affine_Icc' hk, hc, hd]
  have hmaps : MapsTo (k * · + l) (Icc c d) (Icc 0 1) := him ▸ mapsTo_image _ _
  refine ⟨(hγ.comp (by fun_prop) hmaps).congr hg, fun t ht ↦ hg ht ▸ hγC (hmaps ht), ?_⟩
  rw [eVariationOn.eq_of_eqOn hg, eVariationOn.comp_eq_of_monotoneOn _ _
    (fun x _ y _ h ↦ add_le_add_left (mul_le_mul_of_nonneg_left h hk.le) _), him]

/-- Gluing two arcs: if `γ` is continuous on `[0, m]` and on `[m, 1]`, maps both into `C`, and has
variation at most `L` on `[0, m]` and at most `L'` on `[m, 1]`, then it joins `γ 0` and `γ 1` in
`C` with length at most `L + L'`. -/
theorem of_Icc_union {γ : ℝ → E} {m : ℝ} (h0m : 0 ≤ m) (hm1 : m ≤ 1) (ha : γ 0 = a)
    (hc : γ 1 = c) (hγ : ContinuousOn γ (Icc 0 m)) (hγ' : ContinuousOn γ (Icc m 1))
    (hγC : MapsTo γ (Icc 0 m) C) (hγC' : MapsTo γ (Icc m 1) C)
    (hv : eVariationOn γ (Icc 0 m) ≤ L) (hv' : eVariationOn γ (Icc m 1) ≤ L') :
    JoinedInLength C a c (L + L') := by
  have hsplit : Icc (0 : ℝ) 1 = Icc 0 m ∪ Icc m 1 := (Icc_union_Icc_eq_Icc h0m hm1).symm
  refine ⟨γ, ?_, ha, hc, hsplit ▸ hγC.union hγC', ?_⟩
  · rw [hsplit]; exact hγ.union_of_isClosed hγ' isClosed_Icc isClosed_Icc
  · have := eVariationOn.Icc_add_Icc γ (s := univ) h0m hm1 (mem_univ _)
    simp only [univ_inter] at this
    exact this ▸ add_le_add hv hv'

theorem trans (h₁ : JoinedInLength C a b L) (h₂ : JoinedInLength C b c L') :
    JoinedInLength C a c (L + L') := by
  obtain ⟨γ₁, hc₁, h0₁, h1₁, hm₁, hv₁⟩ := h₁
  obtain ⟨γ₂, hc₂, h0₂, h1₂, hm₂, hv₂⟩ := h₂
  let γ : ℝ → E := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hA : EqOn γ (γ₁ ∘ (2 * · + 0)) (Icc 0 (1 / 2)) := fun t ht ↦ by
    simp only [γ, Function.comp_apply, add_zero, if_pos ht.2]
  have hB : EqOn γ (γ₂ ∘ (2 * · + -1)) (Icc (1 / 2) 1) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h
    · norm_num [γ, h1₁, h0₂]
    · simp only [γ, Function.comp_apply, if_neg (not_le.2 h), sub_eq_add_neg]
  obtain ⟨cA, mA, vA⟩ := continuousOn_mapsTo_eVariationOn_of_eqOn_comp_affine two_pos
    (by norm_num) (by norm_num) hc₁ hm₁ hA
  obtain ⟨cB, mB, vB⟩ := continuousOn_mapsTo_eVariationOn_of_eqOn_comp_affine two_pos
    (by norm_num) (by norm_num) hc₂ hm₂ hB
  exact of_Icc_union (by norm_num) (by norm_num) (by simp [γ, h0₁]) (by norm_num [γ, h1₂])
    cA cB mA mB (vA.trans_le hv₁) (vB.trans_le hv₂)

/-- A curve that is `K`-Lipschitz on `[0, 1]` has length at most `K`. -/
theorem of_lipschitzOnWith {γ : ℝ → E} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc 0 1))
    (h0 : γ 0 = a) (h1 : γ 1 = b) (hC : MapsTo γ (Icc 0 1) C) : JoinedInLength C a b K := by
  refine ⟨γ, hγ.continuousOn, h0, h1, hC, ?_⟩
  have hid : eVariationOn (id : ℝ → ℝ) (Icc 0 1) = 1 := by
    have := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
      (a := 0) (b := 1) (by simp) (by simp)
    rwa [inter_self, id, id, sub_zero, ENNReal.ofReal_one] at this
  have := hγ.comp_eVariationOn_le (g := id) (s := Icc 0 1) (mapsTo_id _)
  rwa [Function.comp_id, hid, mul_one] at this

end JoinedInLength
