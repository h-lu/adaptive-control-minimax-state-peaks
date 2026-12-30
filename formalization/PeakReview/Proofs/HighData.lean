module

public import PeakReview.Proofs.HighLoop

/-! The original point and its bounds after the first tightening. -/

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

theorem real_le {x y : ℚ} (h : x ≤ y) : (x:ℝ) ≤ y := Rat.cast_le.mpr h
theorem real_lt {x y : ℚ} (h : x < y) : (x:ℝ) < y := Rat.cast_lt.mpr h
theorem phi_cast (u : ℚ) : (phiQ u:ℝ) = phi (u:ℝ) := by rw [phiQ,phi];push_cast;rfl
theorem scale : (Box.P₀:ℝ) = P (4/3) := by norm_num [Box.P₀,Box.T,P]

structure Live (B : Box) (p : Trial) : Prop where
  sub : underBox highRoot B.c
  inside : inQ B.c (highPoint p)
  actual : p.ready
  high : p.high

theorem Live.d (h : Live B p) : Data p := data h.actual
theorem Live.frange (h : Live B p) : (B.f:ℝ) ≤ p.f ∧ p.f ≤ B.F := h.inside 0
theorem Live.erange (h : Live B p) : (B.e:ℝ) ≤ p.e ∧ p.e ≤ B.E := h.inside 1
theorem Live.srange (h : Live B p) : (B.s:ℝ) ≤ p.s ∧ p.s ≤ B.S₀ := h.inside 2
theorem Live.trange (h : Live B p) : (B.t:ℝ) ≤ p.v ∧ p.v ≤ B.H₀ := h.inside 3
theorem Live.f0 (h : Live B p) : (0:ℝ) ≤ B.f := Rat.cast_nonneg.mpr (h.sub 0).1
theorem Live.e0 (h : Live B p) : (0:ℝ) ≤ B.e := Rat.cast_nonneg.mpr (h.sub 1).1
theorem Live.s0' (h : Live B p) : (0:ℝ) ≤ B.s := Rat.cast_nonneg.mpr (h.sub 2).1
theorem Live.t0 (h : Live B p) : (0:ℝ) ≤ B.t := Rat.cast_nonneg.mpr (h.sub 3).1
theorem Live.F1 (h : Live B p) : (B.F:ℝ) ≤ 1 := by
  simpa using real_le (show B.F ≤ 1 from (h.sub 0).2.2)
theorem Live.E1 (h : Live B p) : (B.E:ℝ) ≤ 1 := by
  simpa using real_le (show B.E ≤ 1 from (h.sub 1).2.2)
theorem Live.fs (h : Live B p) : (B.f:ℝ)*B.s ≤ p.f*p.s :=
  mul_le_mul h.frange.1 h.srange.1 h.s0' h.d.f01.1
theorem Live.et (h : Live B p) : (B.e:ℝ)*B.t ≤ p.e*p.v :=
  mul_le_mul h.erange.1 h.trange.1 h.t0 h.d.e01.1

theorem Live.budget (h : Live B p) : p.f*p.s+p.e*p.v ≤ Box.T ∧ p.r ≤ Box.T := by
  rw [Box.T];push_cast
  exact ⟨by linarith [h.d.safe,h.d.top],by linarith [h.d.support.2,h.d.other_safe,h.d.top]⟩

theorem Live.present (h : Live B p) : ¬Box.T < B.f*B.s+B.e*B.t := by
  have he := (add_le_add h.fs h.et).trans h.budget.1
  exact (show B.f*B.s+B.e*B.t ≤ Box.T by exact_mod_cast he).not_gt

theorem Live.initial_s (h : Live B p) : p.s ≤ B.S₁ := by
  rw [Box.S₁]
  split
  next hf =>
    push_cast
    exact le_min h.srange.2 ((le_div_iff₀ (Rat.cast_pos.mpr hf)).mpr
      (by linarith only [h.budget.1,h.et,mul_le_mul_of_nonneg_right h.frange.1 (s0 p)]))
  exact h.srange.2

theorem Live.t_bound (h : Live B p) : p.v ≤ B.H := by
  rw [Box.H]
  split
  next he =>
    push_cast
    exact le_min h.trange.2 ((le_div_iff₀ (Rat.cast_pos.mpr he)).mpr
      (by linarith only [h.budget.1,h.fs,mul_le_mul_of_nonneg_right h.erange.1 (v0 p)]))
  exact h.trange.2

theorem Live.gap (h : Live B p) (he : 1 ≤ 2*B.e) :
    1/2 ≤ p.e ∧ decay p.f p.e ≤ B.h := by
  have hb := real_le he
  push_cast at hb
  rw [Box.h,ite_eq_left he]
  push_cast
  exact ⟨by linarith [h.erange.1],decay_mono h.frange.1 h.erange.1 (by linarith)⟩

theorem Live.tight (h : Live B p) (he : 1 ≤ 2*B.e) :
    p.s ≤ B.Z ∧ p.m ≤ p.D*B.Z := by
  obtain ⟨hh,hd⟩ := h.gap he
  have ho := h.d.d0 (by linarith : 0 < p.e)
  have hb := h.d.tight hh h.d.top hd
  rw [Box.Z,phi_cast];push_cast
  exact ⟨hb.1,(h.d.aux_pre (hh.trans h.d.past.2.1)).trans (mul_le_mul_of_nonneg_left
    (phi_mono (mul_le_mul h.d.top (ho.2.trans hd) ho.1 (by norm_num))) h.d.pos.le)⟩

