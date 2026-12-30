module

public import PeakReview.Proofs.LowCross

/-! A genuine violation rules out every non-correction closing reason. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace Low

variable {B : Box}

theorem real_le {x y : ℚ} (h : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := Rat.cast_le.mpr h

def localRegion (B : Box) := B.ext = false ∧ 6/5 ≤ min B.m B.n ∧ max B.M B.N ≤ 5/4 ∧
    49/50 ≤ B.a ∧ 33/10 ≤ B.t₀

theorem Live.not_corner (h : Live B p) : ¬localRegion B := by
  rintro ⟨hf,hl,hu,ha,hv⟩
  have ht : p.D ≤ threshold :=
    le_of_not_gt (fun hx => Bool.false_ne_true (hf.symm.trans (h.actual.2.2.mpr hx)))
  obtain ⟨hm,hn⟩ := le_min_iff.mp hl
  obtain ⟨hM,hN⟩ := max_le_iff.mp hu
  have hs := lowCorner.2.2.2 p h.actual.1 h.actual.2.1 ht
    (le_min (le_trans (by simpa using real_le hm) h.mrange.1) (le_trans (by simpa using real_le hn) h.nrange.1))
    (max_le (h.mrange.2.trans (by simpa using real_le hM)) (h.nrange.2.trans (by simpa using real_le hN)))
    ((show 49/50 ≤ (B.a:ℝ) by simpa using real_le ha).trans h.arange.1)
    ((show 33/10 ≤ (B.t₀:ℝ) by simpa using real_le hv).trans h.trange.1)
  have f : Fall p (1/threshold) :=
    ⟨h.d,h.actual.2.1,one_div_pos.mpr threshold_pos,one_div_le_one_div_of_le h.d.pos ht⟩
  rw [show (2:ℝ)/threshold=2*(1/threshold) by ring] at hs
  exact (f.violation h.bad).not_ge hs

theorem Live.not_empty (h : Live B p) : ¬(B.S < B.s₀ ∨ B.H < B.t₀ ∨ B.S+B.H ≤ B.goal) := by
  have hs := h.srange.1.trans h.s_bound
  have ht := h.trange.1.trans h.t_bound
  have hg := h.domain.trans_le (add_le_add h.s_bound h.t_bound)
  exact not_or.mpr ⟨(Rat.cast_le.mp hs).not_gt,not_or.mpr
    ⟨(Rat.cast_le.mp ht).not_gt,(show B.goal < B.S+B.H by exact_mod_cast hg).not_ge⟩⟩

theorem Live.not_sum (h : Live B p) : ¬B.k+B.S ≤ B.goal := by
  have ht := h.violation.trans_le (h.sum.trans (add_le_add h.k_bound h.s_bound))
  exact (show B.goal < B.k+B.S by exact_mod_cast ht).not_ge

theorem Live.not_linear (h : Live B p) : ¬B.raw ≤ B.goal :=
  (Rat.cast_lt.mp (h.violation.trans_le h.raw_bound)).not_ge

theorem Live.not_kink (h : Live B p) : ¬B.k+(1-2*B.a)*B.s+B.r*B.k/B.a ≤ B.goal := by
  have ht := h.violation.trans_le h.kink
  exact (show B.goal < B.k+(1-2*B.a)*B.s+B.r*B.k/B.a by exact_mod_cast ht).not_ge

theorem Live.not_slab (h : Live B p) (hn : 0 < B.n) : ¬B.slab ≤ B.goal :=
  (Rat.cast_lt.mp (h.violation.trans_le ((le_add_of_nonneg_right
    (reverse_nonneg p)).trans (h.slab_bound hn)))).not_ge

theorem Live.not_cross (h : Live B p) (hn : 0 < B.n) : ¬B.val ≤ B.goal :=
  (Rat.cast_lt.mp (h.violation.trans_le (h.crossing hn))).not_ge

structure Correction (B : Box) : Prop where
  en : B.ext = true
  near : B.val ≤ B.goal+1/5
  np : 0 < B.n
  mp : 0 < min B.m B.s
  small : B.S ≤ 7/5
  high : 3 ≤ B.t
  top : B.H ≤ 4
  slope : B.S*B.N ≤ B.m*B.t
  widths : 1+B.J-B.t ≤ (8/25)*min B.m B.n
  signs : B.slab-(2*B.a-1)*B.s ≤ B.goal
  test₁ : B.bound ≤ 2233/500
  test₂ : B.last ≤ 7/2

theorem Live.only_correction (h : Live B p) {reason} (he : B.accept = some reason) :
    reason = .correction ∧ Correction B := by
  have hc := h.not_corner
  unfold localRegion at hc
  rw [Box.accept,ite_eq_right hc,ite_eq_right h.not_empty,ite_eq_right h.not_sum,ite_eq_right h.not_linear,
    ite_eq_right h.not_kink] at he
  split at he
  · contradiction
  next hn =>
    have hp := lt_of_not_ge hn
    rw [ite_eq_right (h.not_slab hp),ite_eq_right (h.not_cross hp)] at he
    split at he
    · contradiction
    next hv =>
      split at he
      · contradiction
      next hw =>
        split at he
        · contradiction
        next ht =>
          split at he
          · contradiction
          next hu =>
            cases he
            push Not at hv hw
            exact ⟨rfl,by simpa using hv.1,hv.2,hp,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,
              hw.2.2.2.2.1,hw.2.2.2.2.2.1,hw.2.2.2.2.2.2.2,le_of_not_gt ht,le_of_not_gt hu⟩

