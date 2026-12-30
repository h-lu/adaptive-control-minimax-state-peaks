module

public import PeakReview.Proofs.BaseChoice

/-! The two individual caps and the coupled cap interpolate to the three exact minima. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

open Poly

variable {z : SecKey} {w : SectionData} {b : SecBase} {i : Fin 2}
  {p q u : Vec 5} {C D : DomainCell 5} {L K : List LF} {f g lo hi : LF} {r : RowRange}

variable {k : Fin 3} {t : ℝ}

theorem Bracket.noise (h : Bracket C w.base k r lo hi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : k ≠ 2) :
    sample w.base lo hi t (bound C lo hi (hscale 2 lp) (hscale 4 lp)) =
      min (2*w.p) (w.total-sample w.base lo hi t id) := by
  have hf : lSum-hscale 2 lp ∈ cuts k := by
    fin_cases k <;> simp [cuts] at *
  rw [h.minimum ht ((mem_breakpoints ..).mpr (.inr (.inr (.inl hf))))
    (show hscale 4 lp = hscale 2 (hscale 2 lp) by ext;simp [hscale];ring),
    form_scale,lp,at_atom];push_cast;rfl

theorem Bracket.mu (h : Bracket C w.base k r lo hi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : k ≠ 1) :
    sample w.base lo hi t (bound C lo hi (hscale 2 lk) (hscale 4 lk)) =
      min (2*w.k) (w.total-sample w.base lo hi t id) := by
  have hf : lSum-hscale 2 lk ∈ cuts k := by
    fin_cases k <;> simp [cuts] at *
  rw [h.minimum ht ((mem_breakpoints ..).mpr (.inr (.inr (.inl hf))))
    (show hscale 4 lk = hscale 2 (hscale 2 lk) by ext;simp [hscale];ring),
    form_scale,lk,at_atom];push_cast;rfl

theorem Bracket.high (h : Bracket C w.base k r lo hi)
    (hb : BaseCell w.base q C) (hh : Halved q C k)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : k ≠ 0) :
    sample w.base lo hi t (bound C lo hi (short C) (hscale 2 (short C))) =
      min (min 2 (2*(w.p+w.k))) (w.total-sample w.base lo hi t id) := by
  have hf : lSum-short C ∈ cuts k := by
    unfold short
    split
    · simp [cuts,hk]
    have he : lSum-hscale 2 (lp+lk) = lc-lk-lp := by
      ext;simp [lSum,hscale];ring
    simp [he,cuts,hk]
  rw [h.minimum ht ((mem_breakpoints ..).mpr (.inr (.inr (.inl hf)))) rfl,short_value hb hh hk]

