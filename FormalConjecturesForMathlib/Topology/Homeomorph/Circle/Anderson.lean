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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Group

/-!
# Anderson's trick (translation form)

`HomeoCircle.Anderson.exists_commutator`: an order automorphism `f` of `ℝ` supported in
`[c, d]` is a commutator `[F, τ]` with `τ` the translation by `T > d - c` and `F` the "infinite
product" of the translated copies `τⁿ f τ⁻ⁿ`, `n ≥ 0` (`bigF`, defined window by window). Used for
the simplicity of the group of homeomorphisms of the circle isotopic to the identity
(`HomeoCircle.mem_closure_conj`).
-/

@[expose] public section

namespace HomeoCircle

namespace Anderson

/-- The window index: `⌊(t - c)/T⌋₊`. -/
noncomputable def win (c T t : ℝ) : ℕ := ⌊(t - c) / T⌋₊

/-- The infinite product of translated copies of `f` on the windows `[c + nT, c + (n+1)T)`. -/
noncomputable def bigF (f : ℝ → ℝ) (c T : ℝ) (t : ℝ) : ℝ :=
  if t < c then t else f (t - win c T t * T) + win c T t * T

variable {f : ℝ ≃o ℝ} {c d T : ℝ}

lemma win_spec (hT : 0 < T) {t : ℝ} (ht : c ≤ t) :
    c + win c T t * T ≤ t ∧ t < c + (win c T t + 1) * T := by
  have h0 : 0 ≤ (t - c) / T := div_nonneg (by linarith) hT.le
  constructor
  · have := Nat.floor_le h0
    rw [win]
    have := mul_le_mul_of_nonneg_right this hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  · have := Nat.lt_floor_add_one ((t - c) / T)
    rw [win]
    have := mul_lt_mul_of_pos_right this hT
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith

/-- `f` maps the window `[c, c + T)` into itself when its support is in `[c, d]` and `d < c + T`. -/
lemma f_mem_window (hf : ∀ x, x < c ∨ d < x → f x = x) (hdT : d < c + T) {s : ℝ}
    (hs : c ≤ s ∧ s < c + T) : c ≤ f s ∧ f s < c + T := by
  constructor
  · by_contra h
    have h : f s < c := not_le.1 h
    have h1 : f (f s) = f s := hf _ (Or.inl h)
    have := f.injective h1
    rw [this] at h
    linarith [hs.1]
  · by_cases hsd : d < s
    · rw [hf s (Or.inr hsd)]; exact hs.2
    · have hsd : s ≤ d := not_lt.1 hsd
      have : f s ≤ f (c + T) := f.monotone (by linarith)
      rw [hf (c + T) (Or.inr hdT)] at this
      rcases this.lt_or_eq with h | h
      · exact h
      · exfalso
        have := f.injective (h.trans (hf (c + T) (Or.inr hdT)).symm)
        linarith

lemma win_eq (hT : 0 < T) {t : ℝ} {n : ℕ} (h1 : c + n * T ≤ t) (h2 : t < c + (n + 1) * T) :
    win c T t = n := by
  rw [win, Nat.floor_eq_iff (div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hT.le)]
  constructor
  · rw [le_div_iff₀ hT]; linarith
  · rw [div_lt_iff₀ hT]; linarith

lemma win_mono {t₁ t₂ : ℝ} (hT : 0 < T) (h : t₁ ≤ t₂) : win c T t₁ ≤ win c T t₂ :=
  Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hT.le)

lemma bigF_mem (hf : ∀ x, x < c ∨ d < x → f x = x) (hT : 0 < T) (hdT : d < c + T) {t : ℝ}
    (ht : c ≤ t) : c + win c T t * T ≤ bigF f c T t ∧ bigF f c T t < c + (win c T t + 1) * T := by
  have hw := win_spec hT ht
  have := f_mem_window hf hdT (s := t - win c T t * T) ⟨by linarith, by linarith⟩
  rw [bigF, if_neg (not_lt.2 ht)]
  constructor <;> linarith [this.1, this.2]

lemma strictMono_bigF (hf : ∀ x, x < c ∨ d < x → f x = x) (hT : 0 < T) (hdT : d < c + T) :
    StrictMono (bigF f c T) := by
  intro t₁ t₂ h
  by_cases h₂ : t₂ < c
  · rw [bigF, bigF, if_pos (h.trans h₂), if_pos h₂]; exact h
  have h₂' : c ≤ t₂ := not_lt.1 h₂
  by_cases h₁ : t₁ < c
  · rw [bigF, if_pos h₁]
    have := bigF_mem hf hT hdT h₂'
    nlinarith [Nat.cast_nonneg (α := ℝ) (win c T t₂)]
  have h₁' : c ≤ t₁ := not_lt.1 h₁
  rcases (win_mono (c := c) hT h.le).lt_or_eq with hw | hw
  · have a1 := bigF_mem hf hT hdT h₁'
    have a2 := bigF_mem hf hT hdT h₂'
    have : ((win c T t₁ : ℕ) : ℝ) + 1 ≤ win c T t₂ := by exact_mod_cast hw
    nlinarith
  · rw [bigF, bigF, if_neg h₁, if_neg h₂, hw]
    have := f.strictMono (show t₁ - win c T t₂ * T < t₂ - win c T t₂ * T by linarith)
    linarith

lemma surjective_bigF (hf : ∀ x, x < c ∨ d < x → f x = x) (hT : 0 < T) (hdT : d < c + T) :
    Function.Surjective (bigF f c T) := by
  intro s
  by_cases hs : s < c
  · exact ⟨s, by rw [bigF, if_pos hs]⟩
  have hs' : c ≤ s := not_lt.1 hs
  set n := win c T s
  have hw := win_spec hT hs'
  have hfs : ∀ x, x < c ∨ d < x → f.symm x = x := fun x hx ↦ by
    rw [OrderIso.symm_apply_eq]; exact (hf x hx).symm
  have hm := f_mem_window (f := f.symm) hfs hdT (s := s - n * T) ⟨by linarith, by linarith⟩
  refine ⟨f.symm (s - n * T) + n * T, ?_⟩
  have hc : ¬ f.symm (s - n * T) + n * T < c := by
    nlinarith [hm.1, Nat.cast_nonneg (α := ℝ) n]
  have hwin : win c T (f.symm (s - n * T) + n * T) = n :=
    win_eq hT (by linarith [hm.1]) (by linarith [hm.2])
  rw [bigF, if_neg hc, hwin]
  simp

lemma bigF_add (hf : ∀ x, x < c ∨ d < x → f x = x) (hT : 0 < T) (hdT : d < c + T) (t : ℝ) :
    bigF f c T (t + T) = f (bigF f c T t + T) := by
  by_cases h1 : t + T < c
  · rw [bigF, if_pos h1, bigF, if_pos (by linarith), hf _ (Or.inl h1)]
  by_cases h2 : t < c
  · have hw : win c T (t + T) = 0 := win_eq hT (by simp; linarith) (by simp; linarith)
    rw [bigF, if_neg h1, hw, bigF, if_pos h2]
    simp
  have h2' : c ≤ t := not_lt.1 h2
  have hw0 := win_spec hT h2'
  have hw : win c T (t + T) = win c T t + 1 :=
    win_eq hT (by push_cast; linarith) (by push_cast; linarith)
  have hm := bigF_mem hf hT hdT h2'
  rw [bigF, if_neg h1, hw, hf (bigF f c T t + T) (Or.inr (by nlinarith [Nat.cast_nonneg (α := ℝ) (win c T t)])),
    bigF, if_neg h2]
  push_cast
  ring_nf

/-- **Anderson's trick (translation form).** An order automorphism `f` of `ℝ` supported in `[c, d]`
is the commutator `[F, τ]` of the translation `τ` by `T > d - c` and an order automorphism `F`
fixing `(-∞, c)`. -/
theorem exists_commutator (hf : ∀ x, x < c ∨ d < x → f x = x) (hT : 0 < T) (hdT : d < c + T) :
    ∃ F : ℝ ≃o ℝ, (∀ x, x < c → F x = x) ∧
      f = F * OrderIso.addRight T * F⁻¹ * (OrderIso.addRight T)⁻¹ := by
  set F := (strictMono_bigF hf hT hdT).orderIsoOfSurjective _ (surjective_bigF hf hT hdT)
  have hF : ∀ t, F t = bigF f c T t := fun _ ↦ rfl
  refine ⟨F, fun x hx ↦ by rw [hF, bigF, if_pos hx], ?_⟩
  have key : F * OrderIso.addRight T = f * OrderIso.addRight T * F := by
    ext t
    simp only [RelIso.mul_apply, OrderIso.addRight_apply, hF]
    exact bigF_add hf hT hdT t
  calc f = f * OrderIso.addRight T * F * F⁻¹ * (OrderIso.addRight T)⁻¹ := by group
    _ = F * OrderIso.addRight T * F⁻¹ * (OrderIso.addRight T)⁻¹ := by rw [← key]

end Anderson

end HomeoCircle
