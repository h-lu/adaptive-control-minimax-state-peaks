module

public import PeakReview.Proofs.LaneForward

/-! The two intermediate modes. The square of the common scale and three times that square are literal integers. -/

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


structure Initial (n : ℕ) where
  z : Pair n
  v : Pair n
  q : Band n
  ok : Test n

def startTwo (z v : Pair n) (q : Band n) : Initial n :=
  let lo := max z.x.lo z.y.lo
  let hi := max z.x.hi z.y.hi
  let q := Band.choose (0 <ᵥ lo) (q.raise (2097152-(3298534883328 : Number n).ceil lo)) q
  let q := q.raise (1099511627776/hi)
  let z := (z.cap ((3298534883328 : Number n).ceil (2097152-q.hi))).norm (1099511627776/q.hi)
  let v := v.norm 1048576
  ⟨z,v,q,(0 <ᵥ hi) ∧ᵥ q.order ∧ᵥ z.order ∧ᵥ v.order⟩

def startOne (z v : Pair n) (q : Band n) : Initial n :=
  let z := (z.cap ((1099511627776 : Number n).ceil q.lo)).norm 1048576
  let lo := max z.x.lo z.y.lo
  let q := Band.choose (0 <ᵥ lo) (q.cap ((1099511627776 : Number n).ceil lo)) q
  let positive := (2097152 ≤ᵥ v.x.hi+v.y.hi)
  let v := (v.sum 2097152).norm (1048576+q.lo.half)
  let q := q.cap ((max v.x.hi v.y.hi-1048576).scale 2)
  ⟨z,v,q,z.order ∧ᵥ positive ∧ᵥ v.order ∧ᵥ q.order⟩

def start (d : ℕ) (z v : Pair n) (q : Band n) :=
  if d=2 then startTwo z v q else startOne z v q

structure Initial.Read (u : Initial n) (j : ℕ) (Z V : Ray) (Q : ZI) : Prop where
  ok : u.ok.val j
  left : u.z.get j = Z
  right : u.v.get j = V
  param : u.q.get j = Q

theorem two_open {z v : Pair n} {q : Band n} {Z V : Ray} {Q : ZI}
    (he : termStart 2 (z.get j) (v.get j) (q.get j) = some (Z,V,Q)) :
    (startTwo z v q).Read j Z V Q := by
  simp only [termStart,ite_true] at he
  obtain ⟨hh,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hq,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hz,he⟩ := Depth.keepGuard.mp he
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  simp only [startTwo]
  constructor
  · simp only [Test.val_both,Bool.and_eq_true,pair_val,order_val,norm_val,limit_val,raise_val,
      band_lt,Number.val_max,Number.val_lt,val_0,Number.val_div,Number.val_diff,Number.val_ceil,← hi_get]
    exact ⟨⟨⟨decide_eq_true hh,hq⟩,(Bool.and_eq_true_iff.mp hz).1⟩,(Bool.and_eq_true_iff.mp hz).2⟩
  · simp only [norm_val,limit_val,Number.val_ceil,Number.val_div,Number.val_diff,← hi_get,
      raise_val,band_lt,Number.val_max];rfl
  · exact norm_val ..
  simp only [raise_val,band_lt,Number.val_max,Number.val_div,Number.val_diff,Number.val_ceil];rfl

theorem one_open {z v : Pair n} {q : Band n} {Z V : Ray} {Q : ZI}
    (he : termStart 1 (z.get j) (v.get j) (q.get j) = some (Z,V,Q)) :
    (startOne z v q).Read j Z V Q := by
  simp only [termStart,ite_eq_right (show ¬ (1:ℕ)=2 by decide),ite_true] at he
  obtain ⟨hh,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hq,he⟩ := Depth.keepGuard.mp he
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  dsimp only [startOne]
  constructor
  · rw [Test.val_both,Test.val_both,Test.val_both]
    simp only [pair_val,order_val,Number.val_le,norm_val,sum_val,limit_val,cap_val,band_lt,
      ←lo_get,←hi_get,←x_get,←y_get,Number.val_diff,Number.val_half,Number.val_scale,Number.val_sum,
      Number.val_ceil,Number.val_max,Bool.and_eq_true]
    exact ⟨⟨Bool.and_eq_true_iff.mp hh,(Bool.and_eq_true_iff.mp hq).1⟩,
      (Bool.and_eq_true_iff.mp hq).2⟩
  · rw [norm_val,limit_val];rfl
  · simp only [norm_val,sum_val,limit_val,band_lt,←lo_get,←x_get,←y_get,Number.val_sum,Number.val_half,
      cap_val,Number.val_max,Number.val_ceil];rfl
  simp only [cap_val,band_lt,Number.val_scale,Number.val_diff,Number.val_max,←lo_get,←hi_get,
    Number.val_ceil,norm_val,limit_val,sum_val,←x_get,←y_get,Number.val_sum,Number.val_half];rfl

theorem start_open {d : ℕ} (hd : d=1 ∨ d=2) {z v : Pair n} {q : Band n}
    {Z V : Ray} {Q : ZI}
    (he : termStart d (z.get j) (v.get j) (q.get j) = some (Z,V,Q)) :
    (start d z v q).Read j Z V Q := by
  rcases hd with rfl | rfl
  · exact one_open he
  exact two_open he

