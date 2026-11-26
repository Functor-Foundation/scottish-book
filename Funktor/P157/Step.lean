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
import Funktor.P157.Covering

/-!
# Scottish Book Problem 157: one step of O'Malley's construction

Node B5 of the blueprint for `ScottishBook157.scottish_book_157`. Given an interval `(c, d)` on
which `f` exceeds `max (f c) (f d) y`, `ScottishBook157.exists_step` produces a level `r` above
that maximum and an interval `(c', d')`, a component of `G_ε({f > r}, (c, d))`, such that
(`ScottishBook157.StepOut`): `[c', d'] ⊆ (c, d)`, `(c', d')` is less than half as long, `f ≤ r` at
`c'` and `d'`, `{f > r}` has relative measure at least `ε/4` in `(c', d')`, at most `ε` in every
interval of `[c, d]` through `c'` or `d'`, and `f > r` somewhere in `(c', d')`.

The level `r` is taken so close to the top of `f` on `(c, d)` that `G_ε({f > r}, (c, d))` is
shorter than half of `(c, d)` and than the length below which `{f > α}` has relative measure less
than `ε/4` near `c` and `d` (for some `α` between the old maximum and `r`); this keeps the
component away from `c` and `d`. This is the argument of [BHR16, Section 3], first part.

## References

* [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScottishBook157

/-- If `f x < y` and `f` is approximately continuous at `x`, then `{f > y}` has small relative
measure in short intervals whose closure contains `x`. -/
lemma exists_dens_lt_of_lt {f : ℝ → ℝ} {x y : ℝ} (hc : ApproxContinuousAt f x) (hxy : f x < y)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, u ≤ x → x ≤ v → u < v → v - u < δ → dens {t | y < f t} u v < η :=
  DensityZeroAtZero.exists_dens_lt ((hc (y - f x) (by linarith)).mono fun h hh ↦ by
    simp only [mem_ofPred_eq] at hh ⊢
    rw [abs_of_pos (by linarith)]
    linarith) hη

/-- A short interval around an interior point of `(c, d)`. -/
lemma exists_Ioo_around {c d x δ : ℝ} (hx : x ∈ Ioo c d) (hδ : 0 < δ) :
    ∃ u v, c ≤ u ∧ u < x ∧ x < v ∧ v ≤ d ∧ v - u < δ := by
  set θ := min (min (x - c) (d - x)) (δ / 4)
  have hθ : 0 < θ := lt_min (lt_min (by linarith [hx.1]) (by linarith [hx.2])) (by linarith)
  have h1 : θ ≤ x - c := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : θ ≤ d - x := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : θ ≤ δ / 4 := min_le_right _ _
  exact ⟨x - θ, x + θ, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The output of one step of O'Malley's construction. -/
structure StepOut (f : ℝ → ℝ) (ε c d y r c' d' : ℝ) : Prop where
  c_lt : c < c'
  lt : c' < d'
  lt_d : d' < d
  half : d' - c' < (d - c) / 2
  level : max (max (f c) (f d)) y < r
  left_le : f c' ≤ r
  right_le : f d' ≤ r
  dens_ge : ε / 4 ≤ dens {t | r < f t} c' d'
  dens_le : ∀ u v, c ≤ u → u < v → v ≤ d → (c' ∈ Ioo u v ∨ d' ∈ Ioo u v) →
    dens {t | r < f t} u v ≤ ε
  exceeds : ∃ t ∈ Ioo c' d', r < f t

/-- One step of O'Malley's construction (node B5), for `0 < ε < 1` and under the hypotheses of
the statement: if `f` exceeds `max (f c) (f d) y` somewhere in `(c, d)`, there are a level `r`
above it and an interval `(c', d')` (in the proof, a component of `G_ε({f > r}, (c, d))`; only the
properties in `StepOut` are exported) well inside `(c, d)`, less than half as long, with `f ≤ r` at
its endpoints. -/
theorem exists_step {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hd : ∀ x, UpperRightApproxDerivPos f x) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {c d y : ℝ}
    (hex : ∃ t ∈ Ioo c d, max (max (f c) (f d)) y < f t) :
    ∃ r c' d', StepOut f ε c d y r c' d' := by
  obtain ⟨t₀, ht₀, hMt₀⟩ := hex
  have hcd : c < d := ht₀.1.trans ht₀.2
  set M := max (max (f c) (f d)) y
  set α := (M + f t₀) / 2
  have hMα : M < α := by simp only [α]; linarith
  have hαt₀ : α < f t₀ := by simp only [α]; linarith
  have hfc : f c < α := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hMα
  have hfd : f d < α := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hMα
  obtain ⟨δc, hδc, hc'⟩ := exists_dens_lt_of_lt (hc c) hfc (show 0 < ε / 4 by positivity)
  obtain ⟨δd, hδd, hd'⟩ := exists_dens_lt_of_lt (hc d) hfd (show 0 < ε / 4 by positivity)
  set ρ := min (min δc δd) ((d - c) / 2)
  have hρ : 0 < ρ := lt_min (lt_min hδc hδd) (by linarith)
  obtain ⟨r, hαr, ⟨t, ht, hrt⟩, hvol⟩ := exists_level_volume_lt hc hd ⟨t₀, ht₀, hαt₀⟩
    (show 0 < ENNReal.ofReal (ε * ρ / 4) from ENNReal.ofReal_pos.2 (by positivity))
  set H := {s | r < f s}
  have hH : NullMeasurableSet H := nullMeasurable_of_approxContinuous hc measurableSet_Ioi
  set G := bigG H c d ε
  -- `t` lies in `G`
  have htG : t ∈ G := by
    obtain ⟨δt, hδt, hdt⟩ := exists_dens_gt (hc t) hrt hε1
    obtain ⟨u, v, hcu, hut, htv, hvd, hlen⟩ := exists_Ioo_around ht hδt
    exact mem_iUnion₂.2 ⟨(u, v), ⟨hcu, hut.trans htv, hvd,
      hdt u v hut.le htv.le (hut.trans htv) hlen⟩, hut, htv⟩
  obtain ⟨c', d', hcomp, htcd, hcc', hd'd⟩ :=
    exists_isComp (isOpen_bigG H c d ε) (bigG_subset H c d ε) htG
  -- the measure of `G` is less than `ρ`
  have hGρ : volume G < ENNReal.ofReal ρ := by
    have h1 := ofReal_mul_volume_bigG_le hH (c := c) (d := d) hε
    have h2 : 4 * volume (H ∩ Ioo c d) < ENNReal.ofReal ε * ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_mul hε.le]
      calc 4 * volume (H ∩ Ioo c d) < 4 * ENNReal.ofReal (ε * ρ / 4) :=
            ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hvol
        _ = ENNReal.ofReal (ε * ρ) := by
            rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
    exact (ENNReal.mul_right_strictMono (by simp [hε]) ENNReal.ofReal_ne_top).lt_iff_lt.1
      (h1.trans_lt h2)
  have hlen : d' - c' < ρ := by
    have := (measure_mono hcomp.subset).trans_lt hGρ
    rwa [Real.volume_Ioo, ENNReal.ofReal_lt_ofReal_iff hρ] at this
  have hρδc : ρ ≤ δc := (min_le_left _ _).trans (min_le_left _ _)
  have hρδd : ρ ≤ δd := (min_le_left _ _).trans (min_le_right _ _)
  have hρhalf : ρ ≤ (d - c) / 2 := min_le_right _ _
  have hge := le_dens_of_isComp hH hε hcomp
  have hHα : H ⊆ {s | α < f s} := fun s (hs : r < f s) ↦ hαr.trans hs
  have hdens_le := fun u v hcu huv hvd hend ↦ dens_le_of_isComp (u := u) (v := v) hcomp hcu huv
    hvd hend
  -- the endpoints of the component lie strictly inside `(c, d)`
  have hc_lt : c < c' := by
    refine lt_of_le_of_ne hcc' fun h ↦ ?_
    have := (dens_mono hHα c' hcomp.lt).trans_lt
      (hc' c' d' h.ge (h ▸ hcomp.lt.le) hcomp.lt (by linarith))
    linarith
  have hlt_d : d' < d := by
    refine lt_of_le_of_ne hd'd fun h ↦ ?_
    have := (dens_mono hHα c' hcomp.lt).trans_lt
      (hd' c' d' (h ▸ hcomp.lt.le) h.ge hcomp.lt (by linarith))
    linarith
  -- `f ≤ r` at the endpoints
  have hend_le : ∀ x, x = c' ∨ x = d' → f x ≤ r := by
    intro x hx
    by_contra hfx
    have hxcd : x ∈ Ioo c d := by
      rcases hx with rfl | rfl
      · exact ⟨hc_lt, hcomp.lt.trans hlt_d⟩
      · exact ⟨hc_lt.trans hcomp.lt, hlt_d⟩
    obtain ⟨δx, hδx, hdx⟩ := exists_dens_gt (hc x) (not_le.1 hfx) hε1
    obtain ⟨u, v, hcu, hux, hxv, hvd, hlen'⟩ := exists_Ioo_around hxcd hδx
    have h1 := hdx u v hux.le hxv.le (hux.trans hxv) hlen'
    have h2 := hdens_le u v hcu (hux.trans hxv) hvd (by
      rcases hx with rfl | rfl
      · exact Or.inl ⟨hux, hxv⟩
      · exact Or.inr ⟨hux, hxv⟩)
    linarith
  refine ⟨r, c', d', ⟨hc_lt, hcomp.lt, hlt_d, by linarith, hMα.trans hαr,
    hend_le c' (Or.inl rfl), hend_le d' (Or.inr rfl), hge, hdens_le, ?_⟩⟩
  -- `{f > r}` meets `(c', d')`
  by_contra hno
  push Not at hno
  have hnull : volume (H ∩ Ioo c' d') = 0 := by
    rw [show H ∩ Ioo c' d' = ∅ from eq_empty_of_forall_notMem fun s ⟨hs, hs'⟩ ↦
      not_lt.2 (hno s hs') hs, measure_empty]
  have : dens H c' d' = 0 := by simp [dens, hnull]
  linarith

end ScottishBook157
