module

public import PeakReview.Proofs.LaneLast

/-! The strict rejection guard and the updates of the two multiplier intervals before the reverse pass. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp BatchOp

variable {i : Fin 32} {c t : Cell 9} {j : ℕ}


def survives (a b : Band n) (q s F G : Number n) : Test n :=
  let rhs := (q*(2199023255552+(2097152-a.hi-b.hi)*q)).down
  (s ≤ᵥ F.scale 2) ∧ᵥ (0 ≤ᵥ G) ∧ᵥ
    (rhs.scale 2 <ᵥ a.hi*(F.scale 2-s.scale 3) + b.hi.scale 2*G)

theorem survives_iff (s G l r f : ℤ) :
    (decide (s≤f) && decide (0≤G) && decide (r<l)) =
      !decide (f<s ∨ G<0 ∨ l≤r) := by
  apply Bool.eq_iff_iff.mpr
  simp [and_assoc]

theorem survives_val (a b : Band n) (q s F G : Number n) :
    (survives a b q s F G).val j =
    !termPass (a.get j) (b.get j) (q.val j) (s.val j) (F.val j) (G.val j) := by
  rw [survives,Test.val_both,Test.val_both,Number.val_le,Number.val_le,Number.val_lt,
    val_0,survives_iff]
  rfl

def payment (q : Band n) := ((q.lo+(q.lo*q.lo).down).scale 2).scale 1048576

def caps (a b q : Band n) (s F G : Number n) : Band n × Band n :=
  let ρ := (q.lo*q.lo).down
  let C := payment q
  let f := F+ρ-(s.scale 3).half
  let l := G+ρ
  let a := Band.choose (0 <ᵥ f) (a.raise ((C-b.hi*l)/f)) a
  let b := b.raise ((C-a.hi*max 0 f)/l)
  (a,b)

def Number.twice (a : Number n) := a+a

theorem Number.val_twice (a : Number n) : a.twice.val j = 2*a.val j := by rw [twice,val_sum,two_mul]

def capTop (a b q : Band n) (F G q2 : Number n) :=
  let ρ := (q.lo*q.lo).down
  let C := payment q
  let l := G+ρ
  Number.choose (0 <ᵥ a.lo) (min q2
    (((a.hi*(F+ρ)+b.hi*l-C).twice).ceil (a.lo.scale 3))) q2

def exactCaps (a b q : ZI) (s F G : ℤ) : ZI × ZI :=
  let N := tScale
  let ρ := q.lo*q.lo/N
  let C := 2*(q.lo+ρ)*N
  let f := F+ρ-3*s/2
  let l := G+ρ
  let a := if 0 < f then raiseI a ((C-b.hi*l)/f) else a
  let b := raiseI b ((C-a.hi*max 0 f)/l)
  (a,b)

def exactTop (a b q : ZI) (F G q2 : ℤ) :=
  let N := tScale
  let ρ := q.lo*q.lo/N
  let C := 2*(q.lo+ρ)*N
  let l := G+ρ
  if 0 < a.lo then min q2
    (roundUp (2*(a.hi*(F+ρ)+b.hi*l-C)) (3*a.lo)) else q2

theorem Cval (q : Band n) :
    (payment q).val j =
    2*((q.get j).lo+(q.get j).lo*(q.get j).lo/tScale)*tScale := by
  rw [mul_comm _ tScale];rfl

theorem caps_val (a b q : Band n) (s F G : Number n) :
    let c := caps a b q s F G
    (c.1.get j,c.2.get j) =
    exactCaps (a.get j) (b.get j) (q.get j) (s.val j) (F.val j) (G.val j) := by
  simp only [caps,exactCaps,Cval,band_lt,raise_val,Number.val_diff,Number.val_mul,Number.val_half,
    Number.val_max,Number.val_scale,Number.val_down,Number.val_div,← hi_get,← lo_get,val_0,Number.val_sum]
  rfl

theorem capTop_val (a b q : Band n) (F G q2 : Number n) :
    (capTop a b q F G q2).val j =
    exactTop (a.get j) (b.get j) (q.get j) (F.val j) (G.val j) (q2.val j) := by
  simp only [capTop,exactTop,Number.val_twice,Cval,pick_lt,Number.val_diff,Number.val_mul,Number.val_scale,
    Number.val_down,Number.val_ceil,Number.val_min,← hi_get,← lo_get,val_0,Number.val_sum]
  rfl

