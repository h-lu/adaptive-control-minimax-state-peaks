module

public import PeakReview.Proofs.HighCap

/-! Soundness of the direct and sign-dependent passes, including zero transverse magnitude. -/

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

variable {A L' : ℚ}

theorem Live.affine (h : Live B p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hl : 0 ≤ (L':ℝ)) (hl' : (L':ℝ) ≤ slack p) :
    leftTerm p+p.e*(3/4+p.r) ≤ (B.F:ℝ)*B.g+B.E*(3/4+B.S)+(1-B.F)*min (B.g:ℝ) B.Y-B.e*L' := by
  have hv := h.d.left₁.trans
    (mul_le_mul_of_nonneg_right (h.d.af.trans h.frange.2) (sub_nonneg.mpr hy))
  have he := mul_le_mul h.erange.2 (add_le_add (le_refl (3/4)) h.s_bound)
    (by linarith [s0 p]) (h.d.e01.1.trans h.erange.2)
  have h₁ := le_min (hy.trans h.g_bound) h.y_bound.2
  unfold slack at hl'
  linarith only [hv,he,mul_le_mul_of_nonneg_right h.erange.1 hl,
    mul_le_mul_of_nonneg_left hl' h.d.e01.1,
    mul_le_mul_of_nonneg_left h.g_bound (h.d.f01.1.trans h.frange.2),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h.F1)]

theorem Live.pass (h : Live B p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hl : 0 ≤ (L':ℝ) ∧ (L':ℝ) ≤ slack p) (ha : p.a ≤ A) (he : B.pass L' A) :
    p.htest := by
  rw [Box.pass,decide_eq_true_iff] at he
  change leftTerm p+p.e*(3/4+p.r) ≤ 7/2
  rcases he with he|he
  · have hh := real_le he
    push_cast at hh
    linarith only [hh,h.affine hy hl.1 hl.2]
  have hh := real_le he
  push_cast at hh
  have hp := mul_le_mul h.erange.2 (add_le_add (le_refl (3/4)) (h.val_bound hl.2))
    (by linarith [h.d.support.1]) (h.d.e01.1.trans h.erange.2)
  linarith only [hh,hp,h.tight_cap hy ha]

theorem Region.alternatives (h : Region B p M N) (he : 1 ≤ 2*B.e)
    (hs : 1 < B.s) (hh : 0 < B.h) :
    (B.aligned M N:ℝ) ≤ slack p ∨ p.a ≤ B.opposite := by
  have hs' : 1 < (B.s:ℝ) := by simpa using real_lt hs
  have hs₀ := hs'.trans_le h.srange.1
  have hμ : (0:ℝ) < B.μ := by
    rw [Box.μ];push_cast
    exact div_pos (sub_pos.mpr hs') (Rat.cast_pos.mpr hh)
  have hu : (B.μ:ℝ) ≤ p.m := by
    obtain ⟨hh',hd⟩ := h.gap he
    obtain ⟨hp,_,hb⟩ := h.d.motion hh' hs₀
    rw [Box.μ];push_cast
    exact (div_le_div₀ (sub_nonneg.mpr hs₀.le) (sub_le_sub h.srange.1 le_rfl) hp hd).trans hb
  obtain ⟨hr,hm,hn⟩ := h.rate_cap'
  have ha : (B.rate M N:ℝ)*(2*p.f*B.μ+p.s-2-p.v) ≤ 2*slack p ∨ p.a*p.s*B.μ ≤ B.Z := by
    rcases (v0 p).eq_or_lt with hv|hv
    · left
      have ht := le_antisymm (h.trange.1.trans_eq hv.symm) h.t0
      have hz : (B.rate M N:ℝ) ≤ 0 := by
        rw [Box.rate];push_cast;rw [ht,zero_div];exact min_le_right _ _
      rw [le_antisymm hz hr];linarith only [h.d.slack0]
    exact h.d.direction hs₀ hv hr hm hn hμ.le hu (h.tight he).1 (h.tight he).2
  rcases ha with ha|ha
  · left
    rw [Box.aligned];push_cast
    refine max_le h.loss_bounds.2 ?_
    have hl : 2*(B.f:ℝ)*B.μ+B.s-2-B.H ≤ 2*p.f*B.μ+p.s-2-p.v := by
      linarith only [mul_le_mul_of_nonneg_right h.frange.1 hμ.le,h.srange.1,h.t_bound]
    linarith only [ha,mul_le_mul_of_nonneg_left hl hr]
  right
  rw [Box.opposite];push_cast
  refine le_min (h.d.af.trans h.frange.2) ?_
  rw [le_div_iff₀ (mul_pos (zero_lt_one.trans hs') hμ)]
  linarith only [ha,mul_le_mul_of_nonneg_right h.srange.1 (mul_nonneg h.d.a0 hμ.le)]

