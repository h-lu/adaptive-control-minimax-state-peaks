module

public import PeakReview.Proofs.OtherStart

/-! Initial terminal contraction in all four domains. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

theorem start_full (ht : termDomain D H) (hd : D ≠ 2)
    (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v)
    (hq : holdsI N₀ Z H.q) (hs : sub (termQ D) Z) : initial H D P Q Z := by
  have hh := need_le ht hd hq
  have hn : need D Z ≤ Q.x.hi+Q.y.hi := Int.cast_le.mp (hh.trans (sum_hi hv))
  obtain ⟨hz',sz⟩ := full_z ht hz hq hs
  obtain ⟨hq',sq⟩ := full_q ht hd hz' hv hq
  obtain ⟨hv',sv⟩ := full_v ht hd hv hq' hh
  obtain ⟨hq'',sq'⟩ := cap_q ht hd hv' hq'
  refine ⟨_,_,_,?_,hz',sz,hv',sv,hq'',sq.trans sq'⟩
  let P' := fullZ D P Z
  let q' := fullQ D P' Q Z
  let Q' := fullV Q (need D Z) q'
  unfold termStart
  dsimp only
  rw [ite_eq_right hd]
  change (do
    guard (rayOK P' && decide (need D Z ≤ Q.x.hi+Q.y.hi))
    guard (rayOK Q' && ordered (capQ Q' q'))
    return (P',Q',capQ Q' q')) = _
  simp only [guard,P',Q',q',ray_ok hz',ray_ok hv',hn,ok hq'',decide_true,Bool.and_self,↓reduceIte]
  rfl

theorem start_ok (ht : termDomain D H) (hz : rayIn N₀ P H.z) (hv : rayIn N₀ Q H.v)
    (hq : holdsI N₀ Z H.q) (hs : sub (termQ D) Z) : initial H D P Q Z := by
  by_cases hd : D = 2
  · subst D;exact start_third ht hz hv hq hs
  exact start_full ht hd hz hv hq hs

theorem square_up (hn : 0 < N) (hq : 0 ≤ q) (hu : (N:ℝ)*q ≤ u) :
    (N:ℝ)*q^2 ≤ (roundUp (u*u) N : ℝ) := by
  have h := mul_nonneg (num hn).le hq
  apply ceil hn
  rw [Int.cast_mul]
  linarith only [mul_le_mul hu hu h (h.trans hu)]

