module

public import PeakReview.Proofs.Descriptors

/-! Restrictions on the projection sign implied by each response order and by the two ambiguity signs. -/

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

theorem Data.negProjection (d : Data z w) (h : z.zone = 0 ∧ z.σ < 0) : w.s ≤ 0 := by
  have hh := d.right
  have h₀ : 0 ≤ w.p*w.b*w.η z :=
    mul_nonneg (mul_nonneg d.p.le d.b.1) (div_nonneg (abs_nonneg _) d.p.le)
  rw [hh,SecKey.τ,ite_eq_left h.1] at h₀
  push_cast at h₀
  have hs : (z.σ : ℝ) < 0 := by exact_mod_cast h.2
  apply nonpos_of_mul_nonpos_right _ d.p
  linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs.le d.v.1) d.x]

theorem Data.posProjection (d : Data z w) (h : z.zone = 1 ∧ 0 < z.σ) : 0 ≤ w.s := by
  have h₀ : 0 ≤ w.p*w.b*w.η z :=
    mul_nonneg (mul_nonneg d.p.le d.b.1) (div_nonneg (abs_nonneg _) d.p.le)
  rw [d.right,SecKey.τ,ite_eq_right (show z.zone ≠ 0 by omega)] at h₀
  push_cast at h₀
  have hs : (0 : ℝ) < z.σ := by exact_mod_cast h.2
  apply nonneg_of_mul_nonneg_right _ d.p
  linarith [mul_nonneg (mul_nonneg hs.le d.v.1) d.x]

theorem Data.signProjection (d : Data z w) (h : z.e ≠ z.ε) :
    (0 < w.s → z.e = 1) ∧ (w.s < 0 → z.e = -1) := by
  have ha := mul_nonneg d.a.1 d.x
  have hb := mul_nonneg d.b.1 d.y
  have hl := d.link
  unfold SecKey.e SecKey.ε at *
  split_ifs at * <;> try contradiction
  · push_cast at hl
    refine ⟨fun hs => ?_,fun _ => rfl⟩
    exfalso;linarith [mul_pos d.p hs]
  push_cast at hl
  refine ⟨fun _ => rfl,fun hs => ?_⟩
  exfalso;linarith [mul_neg_of_pos_of_neg d.p hs]

theorem Data.projections (d : Data z w) :
    (0 < w.s → (1 : ℤ) ∈ z.projections) ∧ (w.s < 0 → (-1 : ℤ) ∈ z.projections) := by
  unfold SecKey.projections
  split
  · next h => simp [not_lt.mpr (d.negProjection h)]
  split
  · next h => simp [not_lt.mpr (d.posProjection h)]
  split
  · next h =>
    exact ⟨fun hs => by simp [(d.signProjection h).1 hs],
      fun hs => by simp [(d.signProjection h).2 hs]⟩
  simp

