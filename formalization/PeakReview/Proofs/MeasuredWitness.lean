module

public import PeakReview.Proofs.LineRows

/-! An upper bound for the actual average of the two measured signs, keeping the lower saturation and the rounded division by two. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


variable {R S p q a b r s : ℝ} {k j f l : ℤ} {pos : Bool}


variable {d : Bool} {D H : ZI}

def measureSide (P Q : Ray) (I K : ZI) := (measuredI false N₀ P Q I K N₀ N₀ N₀).hi
def measureMean (P Q : Ray) (I K : ZI) :=
  roundUp (measureSide P Q I K + measureSide P Q I (negI K)) 2

theorem axis_high (I K D H A : ZI) :
    (axisCut false 1 (-50*N₀) A I K H N₀ N₀ D).hi ≤ A.hi := by
  dsimp only [axisCut]
  split
  · exact min_le_left ..
  split <;> exact le_rfl

theorem axis_witness (ho : I.lo ≤ I.hi) (hk : K.lo ≤ K.hi) (hh : H.hi + N₀ = -l) :
    supportsCut I K D.hi l (max (-50*N₀) (axisCut false 1 (-50*N₀) A I K H N₀ N₀ D).hi) := by
  intro h₀ hc
  simp only [axisCut,h₀,ite_true,one_mul,mul_one] at hc ⊢
  let b := if 0 ≤ H.hi+N₀ then I.hi else I.lo
  have hb : between I b := by unfold b between;split <;>omega
  refine round_witness hb (f := (H.hi+N₀)*b+N₀*D.hi) ?_ hk ?_ h₀ hc
  · rw [hh];linarith
  exact max_le_max le_rfl (min_le_right ..)

theorem measure_high (hp : View P R p) (Q : Ray) (I K : ZI) :
    measureSide P Q I K ≤ P.x.hi+P.y.hi := by
  dsimp only [measureSide,measuredI,Bool.false_eq_true,ite_false]
  apply max_le
  · change -50*N₀ ≤ P.x.hi+P.y.hi
    have := hp.x.hi;have := hp.y.hi;unfold tScale;omega
  exact (axis_high ..).trans ((axis_high ..).trans
    (boxCap P hp.x.hi hp.y.hi le_rfl le_rfl))

theorem measure_x (hp : View P R p) (hq : View Q S q) (hh : H.hi + N₀ = -l) :
    supportsCut P.x Q.x D.hi l (measureSide P Q D H) := by
  dsimp only [measureSide,measuredI,Bool.false_eq_true,ite_false]
  intro h₀ hc
  have hu := axis_high P.y Q.y D (signedI (P.pos == Q.pos) H)
    (axisCut false 1 (-50*N₀) ⟨(N₀*P.x.lo+N₀*P.y.lo)/N₀,roundUp (N₀*P.x.hi+N₀*P.y.hi) N₀⟩
      P.x Q.x H N₀ N₀ D)
  have hs := max_le_max (le_refl (-50*N₀)) hu
  exact (axis_witness hp.x.le hq.x.le hh).mono hp.x.lo le_rfl hs h₀ hc

theorem measure_y (hp : View P R p) (hq : View Q S q)
    (hh : (signedI (P.pos == Q.pos) H).hi + N₀ = -l) :
    supportsCut P.y Q.y D.hi l (measureSide P Q D H) := by
  dsimp only [measureSide,measuredI,Bool.false_eq_true,ite_false]
  exact axis_witness hp.y.le hq.y.le hh

theorem measure_uses (hp : View P R p) (hq : View Q S q)
    (hl : k ≤ measureMean P Q D K) (d : Bool) :
    supportsCut (coord d P) (coord d Q) D.hi (K.lo-N₀)
      (2*k-1-(P.x.hi+P.y.hi)) := by
  have hw : 2*k ≤ measureSide P Q D K+measureSide P Q D (negI K)+1 :=
    (mul_le_mul_of_nonneg_left hl (by decide : (0:ℤ) ≤ 2)).trans (ceil_half _)
  have hc : 2*k-1-(P.x.hi+P.y.hi) ≤ measureSide P Q D K := by
    have := measure_high hp Q D (negI K);omega
  have hc' : 2*k-1-(P.x.hi+P.y.hi) ≤ measureSide P Q D (negI K) := by
    have := measure_high hp Q D K;omega
  cases d
  · cases hs : (P.pos == Q.pos)
    · refine (measure_y hp hq ?_).mono hp.y.lo le_rfl hc
      simp [hs,signedI,negI];ring
    refine (measure_y hp hq ?_).mono hp.y.lo le_rfl hc'
    simp [hs,signedI,negI];ring
  refine (measure_x hp hq ?_).mono hp.x.lo le_rfl hc'
  simp [negI];ring

