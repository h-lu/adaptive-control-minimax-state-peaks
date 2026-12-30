module

public import PeakReview.Proofs.ShiftedAxis

/-! Transport the measured support to shifted integers without changing the pair of axis cuts. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def slice (k N base : ℕ) (t x d c : Band) (s : Bool) (e B : ℕ) (det : Band) : Band :=
  let p := terms s e (bif s then c.l else c.h) x.l x.h N B det.l
  let q := terms s e (bif s then c.h else c.l) x.h x.l N B det.h
  refineAxis k N base t d p q

def axis (k N : ℕ) (p t : Duo) (same : Bool) (det c : Band) (s : Bool) (A B e : ℕ) : Band :=
  let top := up (A *ₙ p.x.h +ₙ B *ₙ p.y.h) N
  let seed := Band.mk (k +ₙ (A *ₙ p.x.l +ₙ B *ₙ p.y.l) /ₙ N) (k +ₙ top)
  let base := k -ₙ top
  let j := slice k N base seed p.x t.x c s e B det
  let z := slice k N base j p.y t.y c (same == s) e A det
  ⟨big base z.l,z.h⟩

variable {k N : ℕ} {d : Band}

theorem slice_val (hN : 0 < N) (hd : d.good) (x c : Band) (s : Bool) (e B : ℕ) (det : Band)
    {base : ℤ} {best : ZI} {b : ℕ} {t : Band}
    (hb : shift k base = b) (ht : translated k best = t.val) :
    translated k (axisCut true N base best x.val d.val (signedI s c.val) e B det.val) =
    (slice k N b t x d c s e B det).val := by
  unfold slice
  dsimp only
  rw [← refine_val _ _ k N d hN hd _ _ b t hb ht]
  cases s <;>
    simp only [terms_val,axisCut,signedI,negI,Band.val,
      Bool.false_eq_true,ite_false,ite_true, true_or,Bool.cond_true,Bool.cond_false]

theorem unsigned (s u : Bool) (v : ZI) :
    signedI s (signedI u v) = signedI (s == u) v := by
  cases s <;> cases u <;> simp [signedI,negI]

theorem axis_val (hN : 0 < N) (p t : Duo) (ht : t.good)
    (s u : Bool) (det c : Band) (δ : Bool) (A B e : ℕ) (k : ℕ) :
    translated k (measuredI true N (p.val s) (t.val u) det.val (signedI δ c.val) A B e) =
    (axis k N p t (s == u) det c δ A B e).val := by
  let top := up (A *ₙ p.x.h +ₙ B *ₙ p.y.h) N
  let seed := Band.mk (k +ₙ (A *ₙ p.x.l +ₙ B *ₙ p.y.l) /ₙ N) (k +ₙ top)
  let init : ZI := ⟨(A*p.x.val.lo+B*p.y.val.lo)/N,roundUp (A*p.x.val.hi+B*p.y.val.hi) N⟩
  have hb : shift k (-init.hi) = ↑(k -ₙ top) := by
    rw [← shift_neg]
    simp only [init,top,up_val,Nat.add_eq,Nat.mul_eq,Int.natCast_add,Int.natCast_mul,Band.val]
  have hi : translated k init = seed.val := by
    unfold seed
    dsimp only [Band.val]
    rw [← shift_nat,← shift_nat]
    simp only [translated,init,top,up_val,Nat.add_eq,Nat.mul_eq,cast_div,
      Int.natCast_add,Int.natCast_mul,Band.val]
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ht
  have h1 := slice_val hN hx p.x c δ e B det hb hi
  have h2 := slice_val hN hy p.y c ((s == u) == δ) e A det hb h1
  obtain ⟨hlo,hhi⟩ := ZI.mk.inj h2
  dsimp only [measuredI,axis,Duo.val,translated,Band.val,ite_true]
  rw [unsigned,shift_max,big_nat,Nat.cast_max]
  exact congrArg₂ ZI.mk (congrArg₂ max hb hlo) hhi

