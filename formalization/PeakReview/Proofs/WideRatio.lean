module

public import PeakReview.Proofs.BaseCases

/-! Derive the four extra subdivisions for positive transfer sign and response order zero from the actual radius. -/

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

namespace Base

theorem total_upper (d : Data z w) (i : Fin 2) : w.response i ≤ 1+w.k+w.p := by
  refine (d.cap i).2.trans ?_
  have h : 0 ≤ w.h z := d.a.1.trans (le_max_left ..)
  rw [SectionData.top,SectionData.total]
  split <;> linarith

theorem zero_radius (d : Data z w) (h : z.zone = 0) (i : Fin 2) :
    sectionRadius z w i ≤ w.x+w.η z := by
  simp only [sectionRadius,SecKey.atResponse,h,show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hh : 0 ≤ w.η z := div_nonneg (abs_nonneg _) d.p.le
  apply add_le_add
  · apply (div_le_iff₀ (by linarith [d.p] : 0 < 2*w.p)).mpr
    rw [mul_comm w.x]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) d.x
  apply (div_le_iff₀ (by linarith [d.k] : 0 < 2*w.k)).mpr
  rw [mul_comm (w.η z)]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) hh

theorem ratio (d : Data z w) (h : z.zone = 0)
    (hr : 2+2/w.q < sectionRadius z w z.row) :
    2*w.p/w.q < 1+(w.k-w.p)*(1-w.x) := by
  have hη := d.pη
  simp [SecKey.τ,SecKey.ε,h] at hη
  have hl := mul_lt_mul_of_pos_left (hr.trans_le (zero_radius d h z.row)) d.p
  have hy : w.y ≤ 1+w.k+w.p := total_upper d 1
  rw [mul_add,mul_div_assoc',mul_comm w.p 2] at hl
  linarith

theorem split_ratio (d : Data z w) (hp : w.p ≤ w.q)
    (hr : 2*w.p/w.q < 1+(w.k-w.p)*(1-w.x)) :
    w.p ≤ 2/5 ∧
    (w.k-w.p ≤ 3/4 → 8*w.p ≤ 7*w.q) ∧
    (w.k-w.p ≤ 1/2 → 4*w.p ≤ 3*w.q) ∧
    (w.k-w.p ≤ 1/4 → 8*w.p ≤ 5*w.q) := by
  have hq := d.p.trans_le hp
  have hl : 2*w.p/w.q ≤ max (5/4) (1+w.k-w.p) := by
    apply hr.le.trans
    rcases le_total w.k w.p with hk|hk
    · have hx : w.x ≤ 1+w.k+w.p := total_upper d 0
      have ht := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hk)
      apply le_trans _ (le_max_left ..)
      nlinarith [d.p,hp.trans d.q,sq_nonneg w.k]
    apply le_trans _ (le_max_right ..)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) d.x]
  have hub (c : ℝ) (hc : 5/4 ≤ c) (hk : 1+w.k-w.p ≤ c) :
      2*w.p ≤ c*w.q := (div_le_iff₀ hq).mp (hl.trans (max_le hc hk))
  refine ⟨?_,fun hk => ?_,fun hk => ?_,fun hk => ?_⟩
  · have h₀ := hub (2-w.p) (by linarith [d.q]) (by linarith [d.k₁])
    linarith [mul_le_mul_of_nonneg_left d.q (show 0 ≤ 2-w.p by linarith [d.p₁])]
  · linarith [hub (7/4) (by norm_num) (by linarith)]
  · linarith [hub (3/2) (by norm_num) (by linarith)]
  linarith [hub (5/4) le_rfl (by linarith)]

