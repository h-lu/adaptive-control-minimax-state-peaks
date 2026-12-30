module

public import PeakReview.Proofs.Transverse

/-! Scaled coordinates and the common endpoint for two consecutive observations. -/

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

theorem Data.f01 (h : Data p) : 0 ≤ p.f ∧ p.f ≤ 1 :=
  h.prefix.width (Nat.le_succ p.t) _ _
theorem Data.e01 (h : Data p) : 0 ≤ p.e ∧ p.e ≤ 1 :=
  h.prefix.width (Nat.le_succ p.t) _ _
theorem Data.a0 (h : Data p) : 0 ≤ p.a := (h.prefix.width le_rfl p.i p.i).1
theorem Data.b0 (h : Data p) : 0 ≤ p.b := (h.prefix.width le_rfl p.i p.j).1
theorem Data.af (h : Data p) : p.a ≤ p.f := h.band.anti _ _
theorem Data.be (h : Data p) : p.b ≤ p.e := h.band.anti _ _
theorem Data.a1 (h : Data p) : p.a ≤ 1 := h.af.trans h.f01.2
theorem Data.b1 (h : Data p) : p.b ≤ 1 := h.be.trans h.e01.2
theorem Data.bal (h : Data p) : |p.a*p.s-p.b*p.v| ≤ 1/p.D := h.band.balance _
theorem s0 (p : Trial) : 0 ≤ p.s := abs_nonneg _
theorem v0 (p : Trial) : 0 ≤ p.v := abs_nonneg _
theorem m0 (p : Trial) : 0 ≤ p.m := abs_nonneg _
theorem n0 (p : Trial) : 0 ≤ p.nMag := abs_nonneg _

def rel (p : Trial) (d : Point) : Point := fun j => (d j-center (p.F p.t p.i) j)/p.D

theorem Data.edge (h : Data p) (r : ℝ) :
    ∃ d ∈ p.F (p.t+1) p.i, rel p d p.i*r ≤ (p.f-2*p.a)* |r| := by
  obtain ⟨d,hd,he⟩ := (closed_row h.band.old _).edge (closed_row h.band.new _)
    (h.band.shrink p.i) p.i r
  refine ⟨_,hd,?_⟩
  change (_ / p.D)*r ≤ (size (p.F p.t p.i) p.i/p.D-
    2*(size (p.F (p.t+1) p.i) p.i/p.D))* |r|
  rw [div_mul_eq_mul_div,←mul_div_assoc,←sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he h.pos.le

theorem Data.current (h : Data p) (hd : d ∈ p.F (p.t+1) p.i) :
    |p.after p.i/p.D-(rel p d p.i*p.z p.i+rel p d p.j*p.z p.j)| ≤ 1/p.D := by
  have he := h.band.data p.i d hd
  rw [dot p.i,Pi.sub_apply,Pi.sub_apply] at he
  simp only [rel,div_mul_eq_mul_div,←add_div,←sub_div,abs_div,abs_of_pos h.pos]
  exact div_le_div_of_nonneg_right he h.pos.le

theorem Data.pre_band (h : Data p) (hn : 0 < p.nMag) :
    Band p.D (p.F (p.t-1)) (p.F p.t) p.pre p.z := by
  have ht : 1 ≤ p.t := by
    by_contra! he
    have hz : p.t = 0 := by omega
    simp [Trial.nMag,Trial.pre,hz,h.prefix.zero] at hn
  have hb := h.prefix.band (Nat.sub_le p.t 1)
  rw [Nat.sub_add_cancel ht] at hb
  exact hb

theorem Data.previous_strip (h : Data p) (hn : 0 < p.nMag) (hd : d ∈ p.F (p.t+1) p.i) :
    |p.z p.i-(rel p d p.i*(p.D*p.pre p.i)+rel p d p.j*(p.D*p.pre p.j))| ≤
      1+p.L-p.f*p.m-p.e*p.nMag := by
  have ht : 1 ≤ p.t := by
    by_contra! he
    have hz : p.t = 0 := by omega
    simp [Trial.nMag,Trial.pre,hz,h.prefix.zero] at hn
  have hc := h.prefix.strips le_rfl ⟨le_rfl,Nat.sub_le p.t 1⟩ hd
  rw [Nat.sub_add_cancel ht] at hc
  let S := p.F (p.t-1) p.i
  let B := p.F p.t p.i
  have hb := h.pre_band hn
  have hδ (j) : |(center B j-center S j)*p.pre j| ≤
      (p.radAt (p.t-1) p.i j-p.radAt p.t p.i j)* |p.D*p.pre j| := by
    have he := (closed_row hb.old _).shift_le (closed_row hb.new _) (hb.shrink p.i) j
    rw [abs_mul,abs_mul,abs_of_pos h.pos,←mul_assoc,sub_mul,mul_comm _ p.D,
      mul_comm (Tape.radAt _ _ _ _) p.D]
    rw [Tape.radAt,Tape.radAt,width_mul h.pos,width_mul h.pos]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr he) (abs_nonneg _)
  change |p.z p.i-(d-center S) ⬝ᵥ p.pre| ≤ 1 at hc
  rw [dot p.i,Pi.sub_apply,Pi.sub_apply] at hc
  change |p.z p.i-(((d p.i-center B p.i)/p.D)*(p.D*p.pre p.i)+
    ((d p.j-center B p.j)/p.D)*(p.D*p.pre p.j))| ≤ _
  rw [←mul_assoc,←mul_assoc ((d p.j-center B p.j)/p.D),div_mul_cancel₀ _ h.pos.ne',
    div_mul_cancel₀ _ h.pos.ne',abs_le]
  unfold Trial.L Trial.f Trial.e Trial.nMag Trial.m
  simp only [Trial.j] at *
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,
    (abs_le.mp (hδ p.i)).1,(abs_le.mp (hδ p.i)).2,(abs_le.mp (hδ (other p.i))).1,
    (abs_le.mp (hδ (other p.i))).2]

