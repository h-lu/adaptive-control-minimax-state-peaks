module

public import PeakReview.Proofs.CutWitness

/-! An applicable coordinate cut survives both subsequent minima and the lower saturation at minus fifty. -/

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


variable {m y k' B₀ A₀ : ℤ} {σ : Bool}

def coord (d : Bool) (P : Ray) := bif d then P.x else P.y
def turn (d : Bool) (P Q : Ray) := bif d then false else !(P.pos == Q.pos)

theorem coord_ok {d : Bool} (hx : 0 ≤ P.x.lo ∧ P.x.lo ≤ P.x.hi)
    (hy : 0 ≤ P.y.lo ∧ P.y.lo ≤ P.y.hi) :
    0 ≤ (coord d P).lo ∧ (coord d P).lo ≤ (coord d P).hi := by
  cases d
  · exact hy
  exact hx

theorem View.coord {d : Bool} (h : View P R p) :
    0 ≤ (Normal.coord d P).lo ∧ (Normal.coord d P).lo ≤ (Normal.coord d P).hi :=
  coord_ok ⟨h.x.lo,h.x.le⟩ ⟨h.y.lo,h.y.le⟩

theorem directed_le (f : ℤ) (I K : ZI) (y m l : ℤ) (p : Bool) :
    directedI f I K y m l p ≤ max (-50*N₀) f := by
  dsimp only [directedI]
  split
  · exact le_max_right ..
  exact max_le_max le_rfl (min_le_left ..)

theorem directed_base (h₀ : 0 ≤ k) (hf : f ≤ k) :
    directedI f I K y m l σ ≤ k :=
  (directed_le ..).trans (max_le (by unfold tScale;omega) hf)

theorem directed_use (hI : 0 ≤ I.lo) (ho : I.lo ≤ I.hi)
    (hK : K.lo ≤ K.hi) (hy : 0 ≤ y) (hm : m ≤ N₀) :
    supportsCut I K y l (directedI f (signedI σ I) K y m l (!σ)) := by
  intro hh h₀
  have hh' : 0 ≤ K.hi := hh.le.trans hK
  have he : signedI σ (signedI σ I) = I := by cases σ <;> simp [signedI,negI]
  simp only [directedI,hh',decide_true,signedI,ite_true,Bool.not_not] at h₀ ⊢
  -- Reintroduce the signed sample without expanding its two projections.
  have he' : (if σ then (if σ then I else negI I) else negI (if σ then I else negI I)) = I := he
  simp only [he',not_le.mpr hh,not_lt.mpr hI,or_self,ite_false] at h₀ ⊢
  let t := if 0 ≤ l then I.lo else I.hi
  have ht : between I t := by unfold between t;split <;> omega
  apply round_witness (k := max (-50*N₀) (min f _)) ht
    (f := y*m-l*t) _ hK _ hh h₀
  · linarith only [mul_le_mul_of_nonneg_left hm hy]
  exact max_le_max le_rfl (min_le_right ..)

theorem cut_after (ht : supportsCut I K y l f) (h : k ≤ max (-50*N₀) f) :
    supportsCut I K y l k := by
  intro h₁ h₂
  have hf := (le_max_iff.mp h).resolve_left h₂.not_ge
  obtain ⟨a,b,ha,hb,he⟩ := ht h₁ (h₂.trans_le hf)
  exact ⟨a,b,ha,hb,(add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_right hf 1)
    (h₁.le.trans hb.1)) _).trans he⟩

theorem use_line {d : Bool} (hp : View P R p) (hq : View Q S q)
    (hy : 0 ≤ y) (ha : A₀ ≤ N₀) (hb : B₀ ≤ N₀) :
    supportsCut (coord d P) (coord d Q) y l
      (E7.line P Q I K y f m A₀ B₀ l (turn d P Q)) := by
  apply cut_after _ (directed_le ..)
  cases d
  · exact directed_use hp.y.lo hp.y.le hq.y.le hy ha
  apply cut_after _ (directed_le ..)
  exact directed_use (σ := true) hp.x.lo hp.x.le hq.x.le hy hb

theorem line_base (h₀ : 0 ≤ k) (hf : f ≤ k) :
    E7.line P Q I K y f m A₀ B₀ l σ ≤ k :=
  directed_base h₀ (directed_base h₀ (directed_base h₀ hf))

