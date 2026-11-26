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

public import Mathlib.Analysis.Normed.Order.Lattice

/-!
# The splitting homeomorphism

Step B of our route to an Oxtoby–Ulam type theorem. `pl a p q b` is the piecewise linear map of `ℝ`
with `a ↦ a`, `p ↦ q`, `b ↦ b`, the identity outside `[a, b]`. For a continuous `φ` with values in
`(a, b)`, not depending on the `i`-th coordinate, `SplitData.homeo` changes the `i`-th coordinate
of `x` by `pl a (φ x) c b`: it carries the region `{x i ≤ φ x}` onto `{x i ≤ c}` and the graph of
`φ` onto the hyperplane `{x i = c}`, and is the identity where `φ x = c` or `x i ∉ (a, b)`.

The inverse `pl a q p b` of `pl a p q b` (`pl_pl`) is checked separately on `[a, p]` and `[p, b]`
(`pl_pl_of_mem_left`, `pl_pl_of_mem_right`), where `pl a p q b` maps into `[a, q]` and `[q, b]`
(`pl_mem_Icc_of_mem_left`, `pl_mem_Icc_of_mem_right`).
-/

@[expose] public section

open Function

namespace OxtobyUlam

/-- The tent function: `0` outside `[a, b]`, `1` at `p`, linear on `[a, p]` and `[p, b]`. -/
noncomputable def tent (a p b s : ℝ) : ℝ := max 0 (min ((s - a) / (p - a)) ((b - s) / (b - p)))

/-- The piecewise linear map with `a ↦ a`, `p ↦ q`, `b ↦ b`, the identity outside `[a, b]`. -/
noncomputable def pl (a p q b s : ℝ) : ℝ := s + (q - p) * tent a p b s

section PL

variable {a p q b s : ℝ}

theorem tent_of_le_left (hs : s ≤ a) (hp : a < p) : tent a p b s = 0 := by
  unfold tent
  have : (s - a) / (p - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_left _ _) this)

theorem tent_of_ge_right (hs : b ≤ s) (hp : p < b) : tent a p b s = 0 := by
  unfold tent
  have : (b - s) / (b - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_right _ _) this)

theorem tent_of_mem_left (h1 : a ≤ s) (h2 : s ≤ p) (hap : a < p) (hpb : p < b) :
    tent a p b s = (s - a) / (p - a) := by
  unfold tent
  have hl : (s - a) / (p - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hr : 1 ≤ (b - s) / (b - p) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h0 : 0 ≤ (s - a) / (p - a) := div_nonneg (by linarith) (by linarith)
  rw [min_eq_left (hl.trans hr), max_eq_right h0]

theorem tent_of_mem_right (h1 : p ≤ s) (h2 : s ≤ b) (hap : a < p) (hpb : p < b) :
    tent a p b s = (b - s) / (b - p) := by
  unfold tent
  have hr : (b - s) / (b - p) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hl : 1 ≤ (s - a) / (p - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h0 : 0 ≤ (b - s) / (b - p) := div_nonneg (by linarith) (by linarith)
  rw [min_eq_right (hr.trans hl), max_eq_right h0]

theorem pl_of_le_left (hs : s ≤ a) (hp : a < p) : pl a p q b s = s := by
  simp [pl, tent_of_le_left hs hp]

theorem pl_of_ge_right (hs : b ≤ s) (hp : p < b) : pl a p q b s = s := by
  simp [pl, tent_of_ge_right hs hp]

theorem pl_self (a p b s : ℝ) : pl a p p b s = s := by simp [pl]

theorem pl_of_mem_left (h1 : a ≤ s) (h2 : s ≤ p) (hap : a < p) (hpb : p < b) :
    pl a p q b s = a + (s - a) * (q - a) / (p - a) := by
  rw [pl, tent_of_mem_left h1 h2 hap hpb]
  have : p - a ≠ 0 := by linarith
  field_simp
  ring

theorem pl_of_mem_right (h1 : p ≤ s) (h2 : s ≤ b) (hap : a < p) (hpb : p < b) :
    pl a p q b s = b - (b - s) * (b - q) / (b - p) := by
  rw [pl, tent_of_mem_right h1 h2 hap hpb]
  have : b - p ≠ 0 := by linarith
  field_simp
  ring

/-- On `[a, p]` the map `pl a p q b` takes values in `[a, q]`. -/
theorem pl_mem_Icc_of_mem_left (h1 : a ≤ s) (h2 : s ≤ p) (hap : a < p) (hpb : p < b)
    (haq : a ≤ q) : pl a p q b s ∈ Set.Icc a q := by
  rw [pl_of_mem_left h1 h2 hap hpb]
  have hpa : p - a ≠ 0 := by linarith
  refine ⟨le_add_of_nonneg_right ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · rw [← sub_nonneg]
    have : q - (a + (s - a) * (q - a) / (p - a)) = (p - s) * (q - a) / (p - a) := by
      field_simp; ring
    rw [this]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- On `[p, b]` the map `pl a p q b` takes values in `[q, b]`. -/
theorem pl_mem_Icc_of_mem_right (h1 : p ≤ s) (h2 : s ≤ b) (hap : a < p) (hpb : p < b)
    (hqb : q ≤ b) : pl a p q b s ∈ Set.Icc q b := by
  rw [pl_of_mem_right h1 h2 hap hpb]
  have hbp : b - p ≠ 0 := by linarith
  refine ⟨?_, sub_le_self _ ?_⟩
  · rw [← sub_nonneg]
    have : b - (b - s) * (b - q) / (b - p) - q = (s - p) * (b - q) / (b - p) := by
      field_simp; ring
    rw [this]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- `pl a q p b` inverts `pl a p q b` on `[a, p]`. -/
theorem pl_pl_of_mem_left (h1 : a ≤ s) (h2 : s ≤ p) (hap : a < p) (hpb : p < b) (haq : a < q)
    (hqb : q < b) : pl a q p b (pl a p q b s) = s := by
  obtain ⟨h1', h2'⟩ := pl_mem_Icc_of_mem_left h1 h2 hap hpb haq.le
  rw [pl_of_mem_left h1' h2' haq hqb, pl_of_mem_left h1 h2 hap hpb]
  have : p - a ≠ 0 := by linarith
  have : q - a ≠ 0 := by linarith
  field_simp
  ring

/-- `pl a q p b` inverts `pl a p q b` on `[p, b]`. -/
theorem pl_pl_of_mem_right (h1 : p ≤ s) (h2 : s ≤ b) (hap : a < p) (hpb : p < b) (haq : a < q)
    (hqb : q < b) : pl a q p b (pl a p q b s) = s := by
  obtain ⟨h1', h2'⟩ := pl_mem_Icc_of_mem_right h1 h2 hap hpb hqb.le
  rw [pl_of_mem_right h1' h2' haq hqb, pl_of_mem_right h1 h2 hap hpb]
  have : b - p ≠ 0 := by linarith
  have : b - q ≠ 0 := by linarith
  field_simp
  ring

/-- `pl a q p b` inverts `pl a p q b`. -/
theorem pl_pl (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b) :
    pl a q p b (pl a p q b s) = s := by
  rcases le_or_gt s a with hs | hs
  · rw [pl_of_le_left hs hap, pl_of_le_left hs haq]
  rcases le_or_gt s p with hs' | hs'
  · exact pl_pl_of_mem_left hs.le hs' hap hpb haq hqb
  rcases le_or_gt s b with hs'' | hs''
  · exact pl_pl_of_mem_right hs'.le hs'' hap hpb haq hqb
  · rw [pl_of_ge_right hs''.le hpb, pl_of_ge_right hs''.le hqb]

theorem continuous_tent {X : Type*} [TopologicalSpace X] {P S : X → ℝ} (hP : Continuous P)
    (hS : Continuous S) (hap : ∀ x, a < P x) (hpb : ∀ x, P x < b) :
    Continuous fun x ↦ tent a (P x) b (S x) := by
  unfold tent
  refine continuous_const.max (Continuous.min ?_ ?_)
  · exact (hS.sub continuous_const).div (hP.sub continuous_const)
      (fun x ↦ by have := hap x; linarith)
  · exact (continuous_const.sub hS).div (continuous_const.sub hP)
      (fun x ↦ by have := hpb x; linarith)

theorem continuous_pl {X : Type*} [TopologicalSpace X] {P Q S : X → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hS : Continuous S) (hap : ∀ x, a < P x) (hpb : ∀ x, P x < b) :
    Continuous fun x ↦ pl a (P x) (Q x) b (S x) := by
  unfold pl
  exact hS.add ((hQ.sub hP).mul (continuous_tent hP hS hap hpb))

/-- `pl a p q b` is monotone: below `p` goes below `q`. -/
theorem pl_le_iff (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b) :
    pl a p q b s ≤ q ↔ s ≤ p := by
  constructor
  · intro h
    by_contra hs
    replace hs := not_le.1 hs
    rcases le_or_gt s b with hsb | hsb
    · rw [pl_of_mem_right hs.le hsb hap hpb] at h
      have : 0 < (s - p) * (b - q) / (b - p) :=
        div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have e : b - (b - s) * (b - q) / (b - p) - q = (s - p) * (b - q) / (b - p) := by
        have : b - p ≠ 0 := by linarith
        field_simp; ring
      linarith
    · rw [pl_of_ge_right hsb.le hpb] at h; linarith
  · intro hs
    rcases le_or_gt s a with hsa | hsa
    · rw [pl_of_le_left hsa hap]; linarith
    · rw [pl_of_mem_left hsa.le hs hap hpb]
      have hpa : p - a ≠ 0 := by linarith
      have e : q - (a + (s - a) * (q - a) / (p - a)) = (p - s) * (q - a) / (p - a) := by
        field_simp; ring
      have : 0 ≤ (p - s) * (q - a) / (p - a) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith

theorem pl_eq_iff (hap : a < p) (hpb : p < b) (haq : a < q) (hqb : q < b) :
    pl a p q b s = q ↔ s = p := by
  constructor
  · intro h
    have h1 : s ≤ p := (pl_le_iff hap hpb haq hqb).1 h.le
    by_contra hne
    have hlt : s < p := lt_of_le_of_ne h1 hne
    rcases le_or_gt s a with hsa | hsa
    · rw [pl_of_le_left hsa hap] at h; linarith
    · rw [pl_of_mem_left hsa.le h1 hap hpb] at h
      have hpa : p - a ≠ 0 := by linarith
      have e : q - (a + (s - a) * (q - a) / (p - a)) = (p - s) * (q - a) / (p - a) := by
        field_simp; ring
      have : 0 < (p - s) * (q - a) / (p - a) :=
        div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
  · rintro rfl
    rw [pl_of_mem_left hap.le le_rfl hap hpb]
    have hpa : s - a ≠ 0 := by linarith
    field_simp
    ring

end PL

/-! ### The splitting homeomorphism -/

/-- Data for a splitting homeomorphism: coordinate `i`, interval `(a, b)`, level `c`, and a
continuous `φ` with values in `(a, b)` that does not depend on the `i`-th coordinate. -/
structure SplitData (n : ℕ) where
  /-- the coordinate -/
  i : Fin n
  /-- left end -/
  a : ℝ
  /-- right end -/
  b : ℝ
  /-- the target level -/
  c : ℝ
  /-- the graph function -/
  φ : (Fin n → ℝ) → ℝ
  continuous_φ : Continuous φ
  a_lt_φ : ∀ x, a < φ x
  φ_lt_b : ∀ x, φ x < b
  a_lt_c : a < c
  c_lt_b : c < b
  φ_update : ∀ x s, φ (update x i s) = φ x

namespace SplitData

variable {n : ℕ} (d : SplitData n)

/-- The forward map: the `i`-th coordinate moves by `pl a (φ x) c b`. -/
noncomputable def fwd (x : Fin n → ℝ) : Fin n → ℝ := update x d.i (pl d.a (d.φ x) d.c d.b (x d.i))

/-- The inverse map. -/
noncomputable def bwd (x : Fin n → ℝ) : Fin n → ℝ := update x d.i (pl d.a d.c (d.φ x) d.b (x d.i))

theorem bwd_fwd (x : Fin n → ℝ) : d.bwd (d.fwd x) = x := by
  simp only [fwd, bwd, d.φ_update, update_self, update_idem]
  rw [pl_pl (d.a_lt_φ x) (d.φ_lt_b x) d.a_lt_c d.c_lt_b, update_eq_self]

theorem fwd_bwd (x : Fin n → ℝ) : d.fwd (d.bwd x) = x := by
  simp only [fwd, bwd, d.φ_update, update_self, update_idem]
  rw [pl_pl d.a_lt_c d.c_lt_b (d.a_lt_φ x) (d.φ_lt_b x), update_eq_self]

/-- The splitting homeomorphism. -/
noncomputable def homeo : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := d.fwd
  invFun := d.bwd
  left_inv := d.bwd_fwd
  right_inv := d.fwd_bwd
  continuous_toFun := continuous_id.update d.i
    (continuous_pl d.continuous_φ continuous_const (continuous_apply d.i) d.a_lt_φ d.φ_lt_b)
  continuous_invFun := continuous_id.update d.i
    (continuous_pl continuous_const d.continuous_φ (continuous_apply d.i) (fun _ ↦ d.a_lt_c)
      (fun _ ↦ d.c_lt_b))

theorem homeo_apply (x : Fin n → ℝ) : d.homeo x = d.fwd x := rfl

theorem homeo_apply_same (x : Fin n → ℝ) : d.homeo x d.i = pl d.a (d.φ x) d.c d.b (x d.i) := by
  simp [homeo_apply, fwd]

theorem homeo_apply_ne (x : Fin n → ℝ) {j : Fin n} (hj : j ≠ d.i) : d.homeo x j = x j := by
  simp [homeo_apply, fwd, hj]

/-- Where `φ x = c` the homeomorphism is the identity. -/
theorem homeo_eq_self_of_φ (x : Fin n → ℝ) (hx : d.φ x = d.c) : d.homeo x = x := by
  simp [homeo_apply, fwd, hx, pl_self]

/-- Outside the slab `a < x i < b` the homeomorphism is the identity. -/
theorem homeo_eq_self_of_not_mem (x : Fin n → ℝ) (hx : x d.i ≤ d.a ∨ d.b ≤ x d.i) :
    d.homeo x = x := by
  rw [homeo_apply, fwd]
  rcases hx with hx | hx
  · rw [pl_of_le_left hx (d.a_lt_φ x), update_eq_self]
  · rw [pl_of_ge_right hx (d.φ_lt_b x), update_eq_self]

/-- The region below the graph goes to the half-space below the level `c`. -/
theorem homeo_le_iff (x : Fin n → ℝ) : d.homeo x d.i ≤ d.c ↔ x d.i ≤ d.φ x := by
  rw [homeo_apply_same]
  exact pl_le_iff (d.a_lt_φ x) (d.φ_lt_b x) d.a_lt_c d.c_lt_b

/-- The graph goes to the hyperplane. -/
theorem homeo_eq_iff (x : Fin n → ℝ) : d.homeo x d.i = d.c ↔ x d.i = d.φ x := by
  rw [homeo_apply_same]
  exact pl_eq_iff (d.a_lt_φ x) (d.φ_lt_b x) d.a_lt_c d.c_lt_b

theorem preimage_le : d.homeo ⁻¹' {y | y d.i ≤ d.c} = {x | x d.i ≤ d.φ x} := by
  ext x; exact d.homeo_le_iff x

theorem preimage_eq : d.homeo ⁻¹' {y | y d.i = d.c} = {x | x d.i = d.φ x} := by
  ext x; exact d.homeo_eq_iff x

theorem homeo_ge_iff (x : Fin n → ℝ) : d.c ≤ d.homeo x d.i ↔ d.φ x ≤ x d.i := by
  have h1 := d.homeo_le_iff x
  have h2 := d.homeo_eq_iff x
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (not_le.1 fun h' ↦ (not_le.2 h) (h1.2 h')).le
    · exact (h2.1 h.symm).symm.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (not_le.1 fun h' ↦ (not_le.2 h) (h1.1 h')).le
    · exact (h2.2 h.symm).symm.le

theorem preimage_ge : d.homeo ⁻¹' {y | d.c ≤ y d.i} = {x | d.φ x ≤ x d.i} := by
  ext x; exact d.homeo_ge_iff x

/-- A splitting datum that is never used (for words of the wrong length). -/
noncomputable def trivial [NeZero n] : SplitData n where
  i := 0
  a := 0
  b := 1
  c := 1 / 2
  φ := fun _ ↦ 1 / 2
  continuous_φ := continuous_const
  a_lt_φ := fun _ ↦ by norm_num
  φ_lt_b := fun _ ↦ by norm_num
  a_lt_c := by norm_num
  c_lt_b := by norm_num
  φ_update := fun _ _ ↦ rfl

end SplitData

end OxtobyUlam
