module

public import PeakReview.Proofs.LossBounds

/-! An extremal transverse row tested against both regressors. -/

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

def relJ (p : Trial) (d : Point) := fun i => (d i-center (p.F p.t p.j) i)/p.D
def firstM (p : Trial) := p.D*p.pre p.i
def secondN (p : Trial) := p.D*p.pre p.j

theorem Data.step (h : Data p) (hs : 1 < p.s) : 1 ≤ p.t := by
  by_contra! ht
  have he : p.t = 0 := by omega
  norm_num [Trial.s,Trial.z,he,h.prefix.zero] at hs

theorem Data.oldJ (h : Data p) (ht : 1 ≤ p.t) (hd : d ∈ p.F p.t p.j) :
    |relJ p d p.i*firstM p+relJ p d p.j*secondN p| ≤
      1+p.v+(1-p.H)*p.m+(1-p.G)*p.nMag := by
  have hb := h.prefix.band (Nat.sub_le p.t 1)
  rw [Nat.sub_add_cancel ht] at hb
  let S := p.F (p.t-1) p.j
  let B := p.F p.t p.j
  have hδ (j) : |(center B j-center S j)*p.pre j| ≤
      (1-p.radAt p.t p.j j)* |p.D*p.pre j| := by
    have he := (closed_row hb.old _).shift_le (closed_row hb.new _) (hb.shrink p.j) j
    have hl := (proj_bounds hb.old p.j j).2
    rw [abs_mul,abs_mul,abs_of_pos h.pos,←mul_assoc,sub_mul,one_mul,
      mul_comm (Tape.radAt _ _ _ _) p.D,Tape.radAt,width_mul h.pos]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (he.trans hl)) (abs_nonneg _)
  have hc : |p.z p.j-(d-center S) ⬝ᵥ p.pre| ≤ 1 := hb.data _ d hd
  rw [dot p.i,Pi.sub_apply,Pi.sub_apply,show other p.i = p.j from rfl] at hc
  change |((d p.i-center B p.i)/p.D)*(p.D*p.pre p.i)+
    ((d p.j-center B p.j)/p.D)*(p.D*p.pre p.j)| ≤ _
  rw [←mul_assoc,←mul_assoc ((d p.j-center B p.j)/p.D),div_mul_cancel₀ _ h.pos.ne',
    div_mul_cancel₀ _ h.pos.ne',abs_le]
  unfold Trial.v Trial.G Trial.H Trial.m Trial.nMag
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,
    (abs_le.mp (hδ p.i)).1,(abs_le.mp (hδ p.i)).2,(abs_le.mp (hδ p.j)).1,
    (abs_le.mp (hδ p.j)).2,le_abs_self (p.z p.j),neg_le_abs (p.z p.j)]

theorem Data.attained (h : Data p) (ht : 1 ≤ p.t) :
    ∃ u w : ℝ, |u| ≤ p.H ∧ |w| ≤ p.G ∧ |u*p.z p.i+w*p.z p.j| = p.r ∧
      |u*firstM p+w*secondN p| ≤ 1+p.v+(1-p.H)*p.m+(1-p.G)*p.nMag := by
  obtain ⟨d,hd,he⟩ := h.greatest.1
  change |(d-center (p.F p.t p.j)) ⬝ᵥ p.z|/p.D = p.r at he
  have hb (i) : |relJ p d i| ≤ p.radAt p.t p.j i := by
    rw [relJ,abs_div,abs_of_pos h.pos]
    exact div_le_div_of_nonneg_right ((closed_row h.band.old _).bounds hd i) h.pos.le
  refine ⟨_,_,hb p.i,hb p.j,?_,h.oldJ ht hd⟩
  rw [dot p.i,Pi.sub_apply,Pi.sub_apply] at he
  simp only [relJ,div_mul_eq_mul_div,←add_div,abs_div,abs_of_pos h.pos]
  exact he

