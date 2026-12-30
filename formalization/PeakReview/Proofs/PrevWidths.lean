module

public import PeakReview.Proofs.Entry

/-! Bounds on the weighted previous states, including the convention at the initial time. -/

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

def f₀ (p : Trial) := p.radAt (p.t-1) p.i p.i
def e₀ (p : Trial) := p.radAt (p.t-1) p.i p.j
def g₀ (p : Trial) := p.radAt (p.t-1) p.j p.j
def h₀ (p : Trial) := p.radAt (p.t-1) p.j p.i
def J (p : Trial) := g₀ p*p.nMag+h₀ p*p.m
def slack (p : Trial) := p.s+p.v-p.r

theorem Data.G01 (h : Data p) : 0 ≤ p.G ∧ p.G ≤ 1 :=
  h.prefix.width (Nat.le_succ p.t) _ _
theorem Data.H01 (h : Data p) : 0 ≤ p.H ∧ p.H ≤ 1 :=
  h.prefix.width (Nat.le_succ p.t) _ _

theorem Data.prev01 (h : Data p) (i j) :
    0 ≤ p.radAt (p.t-1) i j ∧ p.radAt (p.t-1) i j ≤ 1 :=
  h.prefix.width (by omega) _ _

theorem Data.past (h : Data p) :
    p.f ≤ f₀ p ∧ p.e ≤ e₀ p ∧ p.G ≤ g₀ p ∧ p.H ≤ h₀ p :=
  ⟨h.prefix.anti _ _,h.prefix.anti _ _,h.prefix.anti _ _,h.prefix.anti _ _⟩

theorem Data.past1 (h : Data p) : f₀ p ≤ 1 ∧ e₀ p ≤ 1 ∧ g₀ p ≤ 1 ∧ h₀ p ≤ 1 :=
  ⟨(h.prev01 _ _).2,(h.prev01 _ _).2,(h.prev01 _ _).2,(h.prev01 _ _).2⟩

theorem Data.Lsum (h : Data p) : p.L ≤ p.m+p.nMag :=
  add_le_add (mul_le_of_le_one_left (m0 p) h.past1.1)
    (mul_le_of_le_one_left (n0 p) h.past1.2.1)

theorem Data.Jsum (h : Data p) : J p ≤ p.m+p.nMag := by
  rw [J,add_comm (p.m)]
  exact add_le_add (mul_le_of_le_one_left (n0 p) h.past1.2.2.1)
    (mul_le_of_le_one_left (m0 p) h.past1.2.2.2)

theorem Data.historical (h : Data p) (i) :
    p.radAt (p.t-1) i i * |p.D*p.pre i|+
      p.radAt (p.t-1) i (other i)* |p.D*p.pre (other i)| ≤ P p.D-1 := by
  have ht := h.prefix.safe (p.t-1) (Nat.sub_le _ _) i
  rw [abs_mul,abs_mul,abs_of_pos h.pos,Trial.pre,P]
  linarith only [mul_le_mul_of_nonneg_left ht h.pos.le]

theorem Data.Lcap (h : Data p) (ht : p.D ≤ D) : p.L ≤ P D-1 :=
  (h.historical _).trans (sub_le_sub (P_mono h.pos.le ht) le_rfl)

theorem Data.Jcap (h : Data p) (ht : p.D ≤ D) : J p ≤ P D-1 := by
  have he := h.historical p.j
  rw [show other p.j = p.i from twice p.i] at he
  exact he.trans (sub_le_sub (P_mono h.pos.le ht) le_rfl)

theorem Data.before (h : Data p) :
    p.s ≤ 1+p.L-2*p.f*p.m ∧ p.s ≤ 1+p.L-2*p.e*p.nMag ∧
    p.v ≤ 1+J p-2*p.G*p.nMag ∧ p.v ≤ 1+J p-2*p.H*p.m := by
  have he : p.v ≤ 1+J p-2*max (p.G*p.nMag) (p.H*p.m) := by
    rw [J,←add_assoc]
    exact h.prev'
  exact ⟨by linarith only [h.prev,le_max_left (p.f*p.m) (p.e*p.nMag)],
    by linarith only [h.prev,le_max_right (p.f*p.m) (p.e*p.nMag)],
    by linarith only [he,le_max_left (p.G*p.nMag) (p.H*p.m)],
    by linarith only [he,le_max_right (p.G*p.nMag) (p.H*p.m)]⟩

theorem Data.past_balance (h : Data p) : |p.f*p.m-p.e*p.nMag| ≤ 1 := by
  rcases eq_or_ne p.t 0 with ht|ht
  · simp [Trial.m,Trial.nMag,Trial.pre,ht,h.prefix.zero]
  have hb := h.prefix.band (Nat.sub_le p.t 1)
  rw [Nat.sub_add_cancel (show 1 ≤ p.t by omega)] at hb
  have he : abs (p.f* |p.pre p.i|-p.e* |p.pre p.j|) ≤ 1/p.D := hb.balance p.i
  rw [Trial.nMag,Trial.m,abs_mul,abs_mul,abs_of_pos h.pos,
    mul_left_comm p.f,mul_left_comm p.e,←mul_sub,abs_mul,abs_of_pos h.pos]
  exact (mul_le_mul_of_nonneg_left he h.pos.le).trans_eq (mul_div_cancel₀ _ h.pos.ne')

theorem Data.loss (h : Data p) :
    (1-p.H)*p.s+(1-p.G)*p.v ≤ slack p := by
  unfold slack
  linarith only [h.support.2]

theorem Data.slack0 (h : Data p) : 0 ≤ slack p :=
  le_trans (add_nonneg (mul_nonneg (sub_nonneg.mpr h.H01.2) (s0 p))
    (mul_nonneg (sub_nonneg.mpr h.G01.2) (v0 p))) h.loss

