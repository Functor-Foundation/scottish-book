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
import FormalConjectures.ScottishBook.«115»

/-!
# Scottish Book Problem 115 on the line

Proof of `ScottishBook115.scottish_book_115.variants.line`: no homeomorphism of `ℝ` has a dense
forward orbit. A homeomorphism `h` of the line is strictly monotone or strictly antitone; in each
case (according to the positions of `p`, `h p`, `h (h p)`) there is an `h`-invariant set containing
`p` that misses a nonempty open interval.
-/

open ScottishBook115

namespace Funktor.ScottishBook115

open Set

lemma not_denseOrbit_of_invariant (h : ℝ ≃ₜ ℝ) (p : ℝ) (T : Set ℝ) (hT : MapsTo h T T)
    (hp : p ∈ T) (a b : ℝ) (hab : a < b) (hgap : Disjoint (Ioo a b) T) : ¬ DenseOrbit h p := by
  intro hd
  obtain ⟨x, hx, k, rfl⟩ := hd.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab)
  exact hgap.ne_of_mem hx ((hT.iterate k) hp) rfl

/-- Scottish Book Problem 115 for `n = 1`: no homeomorphism of the line has a dense orbit. -/
theorem scottish_book_115_line : ¬ ∃ (h : ℝ ≃ₜ ℝ) (p : ℝ), DenseOrbit h p := by
  rintro ⟨h, p, hd⟩
  rcases h.continuous.strictMono_of_inj h.injective with hm | ha
  · rcases le_or_gt p (h p) with hq | hq
    · refine not_denseOrbit_of_invariant h p (Ici p) (fun x hx ↦ ?_) (self_mem_Ici (a := p)) (p - 1) p
        (by linarith) (disjoint_left.2 fun x hx hxT ↦ ?_) hd
      · exact le_trans hq (hm.monotone hx)
      · exact absurd (mem_Ici.1 hxT) (not_le.2 hx.2)
    · refine not_denseOrbit_of_invariant h p (Iic p) (fun x hx ↦ ?_) (self_mem_Iic (a := p)) p (p + 1)
        (by linarith) (disjoint_left.2 fun x hx hxT ↦ ?_) hd
      · exact (le_trans (hm.monotone hx) hq.le)
      · exact absurd (mem_Iic.1 hxT) (not_le.2 hx.1)
  · have hA := ha.antitone
    rcases lt_or_ge (h p) p with hq | hq
    · rcases le_or_gt p (h (h p)) with hr | hr
      · refine not_denseOrbit_of_invariant h p (Iic (h p) ∪ Ici p) (fun x hx ↦ ?_)
          (Or.inr (self_mem_Ici (a := p))) (h p) p hq (disjoint_left.2 fun x hx hxT ↦ ?_) hd
        · rcases hx with hx | hx
          · exact Or.inr (le_trans hr (hA (mem_Iic.1 hx)))
          · exact Or.inl (hA (mem_Ici.1 hx))
        · rcases hxT with hxT | hxT
          · exact absurd (mem_Iic.1 hxT) (not_le.2 hx.1)
          · exact absurd (mem_Ici.1 hxT) (not_le.2 hx.2)
      · refine not_denseOrbit_of_invariant h p (Icc (h p) p) (fun x hx ↦ ⟨hA hx.2, ?_⟩)
          ⟨hq.le, le_rfl⟩ p (p + 1) (by linarith) (disjoint_left.2 fun x hx hxT ↦ ?_) hd
        · exact le_trans (hA hx.1) hr.le
        · exact absurd hxT.2 (not_le.2 hx.1)
    · rcases le_or_gt p (h (h p)) with hr | hr
      · refine not_denseOrbit_of_invariant h p (Icc p (h p)) (fun x hx ↦ ⟨?_, hA hx.1⟩)
          ⟨le_rfl, hq⟩ (h p) (h p + 1) (by linarith) (disjoint_left.2 fun x hx hxT ↦ ?_) hd
        · exact le_trans hr (hA hx.2)
        · exact absurd hxT.2 (not_le.2 hx.1)
      · have hpq : p < h p := by
          rcases hq.lt_or_eq with hq' | hq'
          · exact hq'
          · rw [← hq', ← hq'] at hr; exact absurd hr (lt_irrefl _)
        refine not_denseOrbit_of_invariant h p (Iic p ∪ Ici (h p)) (fun x hx ↦ ?_)
          (Or.inl (self_mem_Iic (a := p))) p (h p) hpq (disjoint_left.2 fun x hx hxT ↦ ?_) hd
        · rcases hx with hx | hx
          · exact Or.inr (hA (mem_Iic.1 hx))
          · exact Or.inl (le_trans (hA (mem_Ici.1 hx)) hr.le)
        · rcases hxT with hxT | hxT
          · exact absurd (mem_Iic.1 hxT) (not_le.2 hx.1)
          · exact absurd (mem_Ici.1 hxT) (not_le.2 hx.2)

/-- The sanity check `ScottishBook115.DenseOrbit.denseFullOrbit`: the positive semiorbit is part
of the full orbit. -/
theorem denseOrbit_denseFullOrbit {X : Type*} [TopologicalSpace X] {h : X ≃ₜ X} {p : X}
    (hp : DenseOrbit h p) : DenseFullOrbit h p := by
  refine hp.mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨(k : ℤ), ?_⟩
  simp only [zpow_natCast, Equiv.Perm.coe_pow, Homeomorph.coe_toEquiv]

end Funktor.ScottishBook115
