module

public import PeakReview.Proofs.HighData

/-! Tightening before the two passes, with boxes crossing the width one half. -/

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

theorem Live.narrow (h : Live B p) (he : ¬1 ≤ 2*B.e) (hf : 1 ≤ 2*B.f) :
    p.s ≤ phi (4/3*(2-B.f))+4/3*P (4/3)*(1-2*B.e) := by
  have hf' := real_le hf
  have he' := real_lt (lt_of_not_ge he)
  push_cast at hf' he'
  have ht : 0 ≤ 2-p.f := by linarith [h.d.f01.2]
  have hx := phi_mono (mul_le_mul h.d.top (sub_le_sub (le_refl 2) h.frange.1) ht
    (by norm_num : (0:ℝ) ≤ 4/3))
  have hp := mul_le_mul h.d.top (P_mono h.d.pos.le h.d.top)
    (P_pos h.d.pos.le).le (by norm_num : (0:ℝ) ≤ 4/3)
  rcases le_or_gt (1/2) p.e with hb|hb
  · have hs := (h.d.aux hb).trans (phi_mono (mul_le_mul_of_nonneg_left
      (decay_mono (le_refl p.f) hb (by norm_num)) h.d.pos.le))
    rw [show decay p.f (1/2)=2-p.f by norm_num [decay]] at hs
    exact (hs.trans hx).trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num) (P_pos (by norm_num)).le) (by linarith)))
  exact (h.d.prefix.aux' (Nat.le_succ p.t) p.i hb
    (show 1/2 ≤ p.f by linarith [h.frange.1])).trans (add_le_add hx
      (mul_le_mul hp (show 1-2*p.e ≤ 1-2*(B.e:ℝ) by linarith [h.erange.1])
        (show 0 ≤ 1-2*p.e by linarith) (mul_nonneg (by norm_num) (P_pos (by norm_num)).le)))

theorem Live.s_bound (h : Live B p) : p.s ≤ B.S := by
  rw [Box.S]
  split
  next he =>
    push_cast;exact le_min h.initial_s (h.tight he).1
  next he =>
    split
    next hf =>
      rw [Rat.cast_min,Rat.cast_add,phi_cast];push_cast
      rw [scale]
      exact le_min h.initial_s (h.narrow he hf)
    exact h.initial_s

theorem Live.occupied (h : Live B p) : ¬(B.S < B.s ∨ B.H < B.t) :=
  not_or.mpr ⟨(Rat.cast_le.mp (h.srange.1.trans h.s_bound)).not_gt,
    (Rat.cast_le.mp (h.trange.1.trans h.t_bound)).not_gt⟩

theorem Live.initial_m (h : Live B p) : p.m ≤ B.before := by
  rw [Box.before]
  split
  next he =>
    have ht := (h.tight he).2
    have hz := (h.srange.1.trans (h.tight he).1)
    push_cast
    exact ht.trans (mul_le_mul_of_nonneg_right h.d.top (h.s0'.trans hz))
  push_cast;rw [scale];exact (h.d.caps h.d.top).2.2.1

theorem Live.m_bound (h : Live B p) : p.m ≤ B.M₀ := by
  rw [Box.M₀]
  split
  next hf =>
    have hf' : (0:ℝ) < B.f := Rat.cast_pos.mpr hf
    push_cast;rw [scale]
    refine le_min h.initial_m ((le_div_iff₀ (by positivity : (0:ℝ) < 2*B.f)).mpr ?_)
    linarith only [h.srange.1,h.d.before.1,h.d.Lcap h.d.top,mul_le_mul_of_nonneg_right
      h.frange.1 (m0 p)]
  exact h.initial_m

theorem Live.n_bound (h : Live B p) : p.nMag ≤ B.N₀ := by
  have ht := (h.d.caps h.d.top).2.2.2
  rw [Box.N₀]
  split
  next he =>
    have he' : (0:ℝ) < B.e := Rat.cast_pos.mpr he
    push_cast;rw [scale]
    refine le_min ht ((le_div_iff₀ (by positivity : (0:ℝ) < 2*B.e)).mpr ?_)
    linarith only [h.srange.1,h.d.before.2.1,h.d.Lcap h.d.top,mul_le_mul_of_nonneg_right
      h.erange.1 (n0 p)]
  push_cast;rw [scale];exact ht

