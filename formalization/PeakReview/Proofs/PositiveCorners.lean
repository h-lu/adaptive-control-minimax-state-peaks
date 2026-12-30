module

public import PeakReview.Proofs.ActualScore

/-! Move the two free entries to endpoints while keeping the original sign of the affine term. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plus

open Scalar Scalar.Pair

variable {d : Pair} {l a b r w y z : ℝ} {k : PlusKey}

def eBit (e : Bool) : ℝ := if e then 1 else -1
def mBit (m : Bool) (b : ℝ) := if m then 1-b else b-1

def payoff (d : Pair) (r w η e m : ℝ) :=
  let P := e-d.A*(d.c-d.h)
  let Q := d.c-d.f-d.A*m
  let B := d.b*(P+d.A*Q)
  rate d*B*w+(P*m-Q*d.f)*r+d.b*η*P*(1-|r|)+d.b*Q

theorem actual_eq (H : d.Concern l) (r w : ℝ) :
    (actual d).atR r w = payoff d r w (outwardUnit d.P₀) d.e d.m := by
  rw [Score.atR,actual]
  dsimp only
  rw [d.expand_B H.hot.bp.ne',←outward_mul d.P₀]
  unfold payoff P₀ Q₀ F
  ring

theorem pick (x lo hi : ℝ) (h : lo ≤ x ∧ x ≤ hi) (F : ℝ → ℝ)
    (hx : 2 < F x) (ha : (hi-lo)*F x = (hi-x)*F lo+(x-lo)*F hi) :
    2 < F lo ∨ 2 < F hi := by
  rcases h.1.eq_or_lt with rfl|hl
  · exact .inl hx
  by_contra! hf
  linarith [mul_lt_mul_of_pos_left hx (sub_pos.mpr (hl.trans_le h.2)),
    mul_le_mul_of_nonneg_left hf.1 (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left hf.2 (sub_nonneg.mpr hl.le)]

theorem max_sign (H : d.Concern l) (e : Bool) (η : ℝ) (hη : |η| ≤ 1) :
    η*(eBit e-d.A*(d.c-d.h)) ≤ eBit e*(eBit e-d.A*(d.c-d.h)) := by
  have hv : 0 ≤ d.c-d.h := sub_nonneg.mpr ((abs_le.mp H.toGood.h₁).2.trans H.toGood.c₀)
  have hh := mul_nonneg H.hot.Alo hv
  have h₁ := mul_le_of_le_one_left hv H.hot.Ahi.le
  cases e
  · exact mul_le_mul_of_nonpos_right (abs_le.mp hη).1 (by change -1-d.A*(d.c-d.h) ≤ 0;linarith)
  exact mul_le_mul_of_nonneg_right (abs_le.mp hη).2 (by
    change 0 ≤ 1-d.A*(d.c-d.h);linarith [H.hot.vhi])

theorem corner_bad (H : d.Concern l) (h₁ : -1 ≤ r) (h₂ : r ≤ 1)
    (hn : 2 < (actual d).atR r w) :
    ∃ e m, 2 < payoff d r w (eBit e) (eBit e) (mBit m d.b) := by
  let η := outwardUnit d.P₀
  rw [actual_eq H] at hn
  have h : ∃ e, 2 < payoff d r w η (eBit e) d.m := by
    rcases pick d.e _ _ (abs_le.mp H.e) (fun x => payoff d r w η x d.m) hn
      (by unfold payoff;ring) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨e,he⟩ := h
  have h' : ∃ m, 2 < payoff d r w η (eBit e) (mBit m d.b) := by
    rcases pick d.m _ _ (abs_le.mp H.m) (fun x => payoff d r w η (eBit e) x) he
      (by unfold payoff;ring) with h|h
    · rw [E,neg_sub] at h;exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨m,hm⟩ := h'
  refine ⟨e,m,hm.trans_le ?_⟩
  have ha := max_sign H e η (outward_abs _).le
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha H.b)
    (sub_nonneg.mpr (abs_le.mpr ⟨h₁,h₂⟩))
  unfold payoff;linarith

