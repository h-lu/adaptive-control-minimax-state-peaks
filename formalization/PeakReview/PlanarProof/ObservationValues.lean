module
public import PeakReview.PlanarProof.ObservationEvent

/-! Normalized coordinates, including signed supports in both directions.
The center c can be negative. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Plane Mesh Mesh.E4 Mesh.Dual.Directions

def vec (i : Fin 12) (p : Mix) (c : ℝ) : Dual.Point
  | 0 => 1
  | 1 => rayZ p
  | 2 => rayV p
  | 4 => p.a
  | 5 => p.b
  | 6 => p.q
  | 7 => zeta p * gainZ p
  | 8 => eta p * gainV p
  | 10 => eta p * p.F
  | 11 => eta p * p.G
  | 12 => eta p * gainZ p
  | 14 => eta p * outer p c + 1
  | 15 => eta p * outer p (-c) + 1
  | 16 => eta p * inner p c + 1
  | 17 => eta p * radius p
  | 18 => zeta p
  | 19 => eta p
  | 21 => zeta p * |p.v 0|
  | 22 => zeta p * |p.v 1|
  | 25 => area i p
  | 30 => p.q * eta p
  | _ => 0

def situation (i : Fin 12) (p : Mix) : Case :=
  ⟨decide (i.val/4=1),posBit i.val 1,posBit i.val 0,true,decide (1/2 ≤ rayZ p),
    decide (1/2 ≤ rayV p),true,orderedPair (rayV p) (rayZ p) (posBit i.val 0 == posBit i.val 1),
    true,true⟩

theorem specified_case (i : Fin 12) (p : Mix) : ∃ k : Fin 8, frame i.val k.val = situation i p := by
  let c := situation i p
  have keys (a b d : Bool) : ∃ k : Fin 8, posBit k.val 1 = a ∧ posBit k.val 2 = b ∧ posBit k.val 0 = d :=
    by cases a <;> cases b <;> cases d <;> decide
  obtain ⟨k,h₁,h₂,h₃⟩ := keys c.majorZ c.majorV c.orderD
  exact ⟨k,by simp only [frame,h₁,h₂,h₃];rfl⟩

variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool}

theorem evalD : (situation i p).D.val (vec i p c) = area i p :=
  Normal.eval_det (e := vec i p c) (p := v) (q := z) (j := 25)
    (same := posBit i.val 0 == posBit i.val 1) rfl

theorem center_eq :
    (centered sg).val (vec i p c) = zeta p*(1+polarity sg |p.v 0|) := by
  cases sg <;> simp [centered,polarity,Normal.l_add,Normal.l_sub,Z,v₁,Dual.Lin.val,vec] <;> ring

theorem fullH : priceH.val (vec i p c) = eta p*outer p c := add_sub_cancel_right _ _
theorem fullK : priceK.val (vec i p c) = eta p*outer p (-c) := add_sub_cancel_right _ _
theorem innerU : priceU.val (vec i p c) = eta p*inner p c := add_sub_cancel_right _ _

namespace Choice
variable (e : Choice i p c sg)
include e

theorem mean : outer p c + outer p (-c) = 2*radius p := by
  unfold outer E4.radius measuredRad
  rcases (abs_eq (abs_nonneg _)).mp e.magnitude with h|h
  · rw [h];ring
  rw [h,neg_neg];ring

theorem H : Quote (rayV p) (rayZ p) (area i p) (eta p * outer p c) 1 1
    (zeta p*(1+polarity sg |p.v 0|))
    (zeta p*(1+polarity (sg == rel (situation i p)) |p.v 0|)) :=
  quote (e.full e.magnitude) e.vUnit e.zUnit e.lhs e.rhs

theorem K : Quote (rayV p) (rayZ p) (area i p) (eta p * outer p (-c)) 1 1
    (zeta p*(1-polarity sg |p.v 0|))
    (zeta p*(1-polarity (sg == rel (situation i p)) |p.v 0|)) :=
  quote (opposite_of (e.full e.magnitude)) e.vUnit e.zUnit e.lhs.neg e.rhs.neg

theorem Ucost : Quote (rayV p) (rayZ p) (area i p) (eta p * inner p c) (1-p.a) (1-p.b)
    (zeta p*(1-gainZ p+polarity sg |p.v 0|))
    (zeta p*(1-gainZ p+polarity (sg == rel (situation i p)) |p.v 0|)) :=
  quote (e.reduced e.magnitude) e.vUnit e.zUnit e.lhs e.rhs

theorem Rtop : eta p * radius p ≤ 1 := by
  have hw := congrArg (fun t => eta p*t) e.mean
  linarith only [hw,e.H.top,e.K.top]

theorem Rlong (hd : i.val/4 = 1) : 14*eta p ≤ 3*(eta p*radius p) := by
  have hl := large_sum e.domain ((regions e.domain).2.2.1 hd)
  linarith only [mul_le_mul_of_nonneg_left hl e.vUnit.pos.le]

theorem axis_gain : 2*gainZ p ≤ p.F+6*(1-p.b) := by
  have hb := e.phys.b
  have hg := e.phys.g
  by_cases ht : p.b ≤ 1/2
  · linarith only [hg,ht,e.phys.fp]
  by_contra! hn
  have hp : 0 < p.b := by linarith only [ht]
  apply e.bad
  apply Cuts.mixAxis _ _ e.domain hp
  change p.a*(p.F-2*gainZ p+2*(1-p.b)+2*(1-p.b)*gainZ p/p.b) ≤
    (1-p.b)*(p.q+2*(1-gainZ p))
  have hu : 2*(1-p.b)*gainZ p/p.b ≤ 4*(1-p.b) := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left
      (by linarith only [ht,hg] : gainZ p ≤ 2*p.b) (sub_nonneg.mpr hb.2)]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos e.phys.a.1 (by linarith only [hn,hu]))
    (mul_nonneg (sub_nonneg.mpr hb.2) (by linarith only [e.phys.q.1,hg]))

end Choice
end StatePeaks.Proof.PlanarProof.Observation
