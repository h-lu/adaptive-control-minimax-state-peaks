module

public import PeakReview.PlanarProof.LongRows

/-! Real counterexamples in domains zero and three give positive
normalizing lengths and hence a concrete point of the polynomial system. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Long
open Plane Plane.Terminal Mesh

structure Event (i : Fin 32) (p : Later) : Prop where
  domain : termDomain (i.val/8) p
  long : i.val/8 = 0 ∨ i.val/8 = 3
  side : termSign i p
  bad : ¬ termGoal p

def small (i : Fin 32) := decide (i.val/8=3)
def az (p : Later) := (oneNorm p.z)⁻¹
def av (p : Later) := (oneNorm p.v)⁻¹
def ax (p : Later) := (oneNorm p.x)⁻¹

def vec (p : Later) : Dual.Point
  | 0 => 1
  | 1 => az p * |p.z 0|
  | 2 => av p * |p.v 0|
  | 3 => ax p * |p.x 0|
  | 4 => p.a
  | 5 => p.b
  | 6 => p.q
  | 7 => az p * p.g
  | 8 => av p * p.r
  | 9 => ax p * p.s
  | 10 => ax p * p.F
  | 11 => ax p * p.G
  | 12 => az p * widthZ p 0
  | 13 => az p * widthZ p 1
  | 14 => av p * widthV p 0
  | 15 => av p * widthV p 1
  | 18 => az p
  | 19 => av p * p.q
  | 20 => ax p * p.q
  | 21 => az p * |p.v 0|
  | 22 => az p * |p.v 1|
  | 23 => av p * |p.x 0|
  | 24 => av p * |p.x 1|
  | 25 => av p * az p * |cross p.v p.z|
  | 26 => ax p * az p * |cross p.x p.z|
  | 27 => ax p * av p * |cross p.x p.v|
  | 28 => az p * oneNorm p.v
  | 29 => av p * oneNorm p.x
  | 30 => p.q * (ax p * p.q)
  | _ => 0

def situation (i : Fin 32) (p : Later) :=
  Dual.Directions.which i.val (vec p 1) (vec p 2) (vec p 3)

variable {i : Fin 32} {p : Later}
namespace Event
variable (E : Event i p)
include E

theorem H : Data (i.val/8) p := data E.domain

theorem single : i.val/8 ≠ 2 := by rcases E.long with h|h <;> omega

theorem limits :
    (bif small i then 1/4 ≤ p.q ∧ p.q ≤ 1/2 ∧ ‖p.z‖ ≤ 2
     else 1/2 ≤ p.q ∧ p.q ≤ 3/4 ∧ ‖p.z‖ ≤ 1) ∧ 2+2/p.q ≤ oneNorm p.v := by
  have he := E.long
  rcases E.domain.1 with ⟨h,hq,hz,hv,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,hl,hu,hz,hv,_⟩
  · simp only [small,h,show decide (0=3) = false by decide,Bool.cond_false]
    exact ⟨⟨hq.1,hq.2,hz⟩,hv⟩
  · omega
  · omega
  simp only [small,h,decide_true,Bool.cond_true]
  exact ⟨⟨hl,hu,hz⟩,hv⟩

theorem zWidth (j : Fin 2) :
    0 ≤ widthZ p j ∧ widthZ p j ≤ 1 ∧ |p.v j| + 2*widthZ p j ≤ 1+oneNorm p.z := by
  obtain ⟨f,hf⟩ := (E.H.active j).1
  exact ⟨(by positivity : 0 ≤ |(f-f) ⬝ᵥ p.z|/2).trans (E.H.width_z j f hf f hf),
    min_le_left _ _,by
      have h : widthZ p j ≤ (1+oneNorm p.z-|p.v j|)/2 := min_le_right _ _
      linarith only [h]⟩

theorem vWidth (j : Fin 2) :
    0 ≤ widthV p j ∧ widthV p j ≤ p.q ∧ |p.x j| - p.q + 2*widthV p j ≤ radiusV p j := by
  obtain ⟨f,hf⟩ := (E.H.next j).1
  exact ⟨(by positivity : 0 ≤ |(f-f) ⬝ᵥ p.v|/2).trans (E.H.width_v j f hf f hf),
    min_le_left _ _,by
      have h : widthV p j ≤ (p.q+radiusV p j-|p.x j|)/2 := min_le_right _ _
      linarith only [h]⟩

theorem vTop (j : Fin 2) : |p.v j| ≤ 1+oneNorm p.z := by
  linarith only [(E.zWidth j).1,(E.zWidth j).2.2]

theorem xTop (j : Fin 2) : |p.x j| ≤ p.q+oneNorm p.v := by
  have hh : radiusV p j ≤ oneNorm p.v := radius_cap E.H.active _ _
  linarith only [(E.vWidth j).1,(E.vWidth j).2.2,hh]

theorem lenV : oneNorm p.v ≤ 2+2*oneNorm p.z := by
  rw [oneNorm]
  linarith only [E.vTop 0,E.vTop 1]

theorem lenX : oneNorm p.x ≤ 2*p.q+2*oneNorm p.v := by
  rw [oneNorm]
  linarith only [E.xTop 0,E.xTop 1]

theorem lenLow : p.q*(oneNorm p.v-2) ≥ 2 := by
  rw [mul_comm]
  exact (div_le_iff₀ E.H.qpos).mp (by linarith only [E.limits.2])

theorem lenZ : 1 ≤ p.q*oneNorm p.z := by
  linarith only [E.lenLow,mul_le_mul_of_nonneg_left E.lenV E.H.qpos.le]

theorem qx : p.q ≤ oneNorm p.x := by
  have hx := E.H.x
  rw [norm_max] at hx
  exact hx.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)))

theorem zUnit : RealRay.Unit p.z (posBit i.val 2) (az p) (vec p 1) := by
  exact RealRay.unit E.side.1 (pos_of_mul_pos_right (zero_lt_one.trans_le E.lenZ) E.H.qpos.le)

theorem vUnit : RealRay.Unit p.v (posBit i.val 1) (av p) (vec p 2) := by
  exact RealRay.unit E.side.2.1 ((by have := E.H.qpos; positivity : 0 < 2+2/p.q).trans_le E.limits.2)

theorem xUnit : RealRay.Unit p.x (posBit i.val 0) (ax p) (vec p 3) :=
  RealRay.unit E.side.2.2 (E.H.qpos.trans_le E.qx)

theorem zHigh : az p ≤ p.q := by
  have hu := E.zUnit
  have he := mul_le_mul_of_nonneg_left E.lenZ hu.pos.le
  rw [← mul_assoc,mul_right_comm,hu.sum] at he
  simpa only [one_mul,mul_one] using he

theorem xHigh : ax p*p.q ≤ 1 :=
  (mul_le_mul_of_nonneg_left E.qx E.xUnit.pos.le).trans_eq E.xUnit.sum

theorem entry : |p.v 0| + p.g + p.a* |p.z 0| + p.b* |p.z 1| ≤ 1+oneNorm p.z := by
  have hh := E.H
  rw [oneNorm]
  linarith only [(laterBounds _ _ E.domain).2.2.2.2.2.2.2.1 E.single]

end Event
end StatePeaks.Proof.PlanarProof.Long
