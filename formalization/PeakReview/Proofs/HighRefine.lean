module

public import PeakReview.Proofs.HighIter

/-! The exceptional refinement for lower transverse endpoints between one third and one half. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace High

variable {B : Box} {M N : ℚ}

theorem Live.reject_small (h : Live B p) (hm : p.m ≤ M) (hn : p.nMag ≤ N)
    (he : 2*B.e < 1) (hs : 1+(1-B.f)*M+(1/2-B.e)*N < B.s) : 1/2 < e₀ p := by
  by_contra! hh
  have he' : 2*(B.e:ℝ)<1 := by simpa using real_lt he
  have h₁ := mul_le_mul (sub_le_sub h.d.past1.1 h.frange.1) hm (m0 p)
    (sub_nonneg.mpr (h.frange.1.trans h.d.f01.2))
  have h₂ := mul_le_mul (sub_le_sub hh h.erange.1) hn (n0 p) (by linarith)
  have h₃ := real_lt hs
  push_cast at h₃
  have hp : p.L = f₀ p*p.m+e₀ p*p.nMag := rfl
  linarith only [h.d.before.1,h.d.before.2.1,hp,h₁,h₂,h₃,h.srange.1]

theorem Live.reject_medium (h : Live B p) (he : 1 ≤ 3*B.e) (hs : 1/2 < e₀ p)
    (hx : B.x ≤ 3) (hy : phiQ B.x < B.s) : 2*p.e < e₀ p := by
  by_contra! hh
  have he' : 1 ≤ 3*(B.e:ℝ) := by simpa using real_le he
  have hp : (0:ℝ) < B.e := by linarith
  have hv := hp.trans_le h.erange.1
  have hd := decay_mono h.frange.1 h.erange.1 hp
  have hc := h.d.d0 hv
  have hm : p.D*decay p.f p.e ≤ B.x := by
    rw [Box.x];push_cast
    exact mul_le_mul h.d.top hd (hc.1.trans hc.2) (by norm_num)
  have hr := phi_le (mul_nonneg h.d.pos.le hc.1)
    (mul_le_mul_of_nonneg_left hc.2 h.d.pos.le)
    (hm.trans (show (B.x:ℝ) ≤ 3 by simpa using real_le hx))
  have hk := mul_le_mul_of_nonneg_left (h.d.aux_pre hs.le) (sub_nonneg.mpr hc.2)
  have hl := real_lt hy
  rw [phi_cast] at hl
  linarith only [h.d.hm' hv hh,hk,hr,phi_mono hm,hl,h.srange.1]

theorem Live.refined (h : Live B p) (hm : p.m ≤ M) (hn : p.nMag ≤ N)
    (he : 1 ≤ 3*B.e) (he' : 2*B.e < 1)
    (hx : B.x ≤ 3 ∧ phiQ B.x < B.s ∧ 1+(1-B.f)*M+(1/2-B.e)*N < B.s) :
    p.m ≤ B.better M := by
  have hs := h.reject_small hm hn he' hx.2.2
  have hb := h.reject_medium he hs hx.1 hx.2.1
  have hp : (0:ℝ) < B.e := by
    have hh := real_le he;push_cast at hh;linarith
  have hl : 2*(B.e:ℝ) ≤ e₀ p := by linarith [h.erange.1]
  have hd := decay_mono (h.frange.1.trans h.d.past.1) hl (by positivity)
  have hc := (h.d.d0 (hp.trans_le h.erange.1)).1
  rw [Box.better,Rat.cast_min,Rat.cast_mul,phi_cast]
  push_cast
  exact le_min hm ((h.d.aux_pre hs.le).trans (mul_le_mul h.d.top
    (phi_mono (mul_le_mul h.d.top hd hc (by norm_num)))
    (phi_pos (mul_nonneg h.d.pos.le hc)).le (by norm_num)))

theorem Live.after_refine (h : Live B p) :
    ∃ M N : ℚ, p.m ≤ M ∧ p.nMag ≤ N ∧ B.accept = B.padded M N := by
  obtain ⟨M,hm,hb⟩ := h.two_passes
  have hn := h.shrink hm
  have hz := not_or.mpr ⟨(Rat.cast_nonneg.mp ((m0 p).trans hm)).not_gt,
    (Rat.cast_nonneg.mp ((n0 p).trans hn)).not_gt⟩
  rw [hb,Box.tail]
  rw [ite_eq_right hz]
  split
  next he =>
    split
    next hx => exact ⟨_,_,h.refined hm hn he.2.1 he.2.2 hx,hn,rfl⟩
    exact ⟨_,_,hm,hn,rfl⟩
  exact ⟨_,_,hm,hn,rfl⟩

