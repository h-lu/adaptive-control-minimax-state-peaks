module

public import PeakReview.Proofs.ShiftedSlab

/-! Combine the six shifted support values. A floor on a signed upper endpoint can only increase it. Both lower endpoints used with a negative sign are recovered exactly. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def padding (N : ℕ) (p : Duo) := 0x1000000000000000000 +ₙ N +ₙ p.x.h +ₙ p.y.h

structure Gains where
  r : ℕ
  s : ℕ
  half : ℕ
  bias : ℕ
  pair : ℕ

def halfUp (t : ℕ) := (t +ₙ 1) /ₙ 2

def combine (k : ℕ) (p n j l w t : Band) : Gains :=
  ⟨halfUp (p.h +ₙ n.h),halfUp (w.h +ₙ t.h),
    halfUp (big (j.h +ₙ n.h) (l.h +ₙ p.h)),
    big (j.h +ₙ halfUp (2 *ₙ k +ₙ n.h -ₙ p.l)) (l.h +ₙ halfUp (2 *ₙ k +ₙ p.h -ₙ n.l)),
    j.h +ₙ l.h⟩

def gains (N : ℕ) (p t : Duo) (same : Bool) (det : Band) (a b g : ℕ) : Gains :=
  let k := padding N p
  let f := axis k N p t same det
  combine k (f p.x true N N N) (f p.x false N N N)
    (f p.x true (N -ₙ a) (N -ₙ b) (N -ₙ g)) (f p.x false (N -ₙ a) (N -ₙ b) (N -ₙ g))
    (f p.y true N N N) (f p.y false N N N)

structure Enough (k : ℕ) (g : Gains) (f : BoundsI) : Prop where
  r : f.r+k ≤ g.r
  s : f.s+k ≤ g.s
  half : f.half+k ≤ g.half
  bias : f.bias+2*(k:ℤ) ≤ g.bias
  pair : f.pairSum+2*(k:ℤ) ≤ g.pair

theorem half_val (x : ℕ) : (halfUp x : ℤ) = ((x:ℤ)+1)/2 := by
  simp only [halfUp,cast_div,Nat.add_eq,Int.natCast_add,Int.natCast_one,Nat.cast_ofNat]

theorem combine_enough (k : ℕ) (P Q J L W T : ZI) (p q j l w t : Band)
    (hp : translated k P = p.val) (hq : translated k Q = q.val)
    (hj : translated k J = j.val) (hl : translated k L = l.val)
    (hw : translated k W = w.val) (ht : translated k T = t.val)
    (hp' : -(k:ℤ) ≤ P.lo) (hq' : -(k:ℤ) ≤ Q.lo) :
    Enough k (combine k p q j l w t)
      ⟨roundUp (P.hi+Q.hi) 2,roundUp (W.hi+T.hi) 2,
        roundUp (max (J.hi+Q.hi) (L.hi+P.hi)) 2,
        max (J.hi+roundUp (Q.hi-P.lo) 2) (L.hi+roundUp (P.hi-Q.lo) 2),J.hi+L.hi⟩ := by
  have hu {x : ZI} {y : Band} (h : translated k x = y.val) : x.hi + (k:ℤ) ≤ y.h := by
    have h₀ := (ZI.mk.inj h).2
    unfold shift at h₀
    omega
  have hd {x : ZI} {y : Band} (h : translated k x = y.val) (hh : -(k:ℤ) ≤ x.lo) :
      x.lo + (k:ℤ) = y.l := by
    have h₀ := (ZI.mk.inj h).1
    unfold shift at h₀
    omega
  have ep := hd hp hp'
  have eq := hd hq hq'
  replace hp := hu hp
  replace hq := hu hq
  replace hj := hu hj
  replace hl := hu hl
  replace hw := hu hw
  replace ht := hu ht
  constructor <;> simp only [combine,half_val,big_nat,Nat.cast_max,cast_sub,
    Nat.add_eq,Nat.mul_eq,Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat,
    ceil_eq (by norm_num : (0:ℤ) < 2)] <;> omega

theorem lower_kept {N : ℕ} (hN : 0 < N) (p : Duo) (s : Bool)
    (z : Ray) (det c : ZI) :
    -(padding N p : ℤ) ≤ (measuredI true N (p.val s) z det c N N N).lo := by
  apply le_trans _ (le_max_left _ _)
  change _ ≤ -roundUp ((N:ℤ)*p.x.h+(N:ℤ)*p.y.h) N
  have he : (N:ℤ)*p.x.h+(N:ℤ)*p.y.h = ((p.x.h:ℤ)+p.y.h)*N + 0 := by ring
  rw [he,moveCeil _ _ (by omega : (0:ℤ) < N)]
  simp only [padding,roundUp,neg_zero,Int.zero_ediv,Nat.add_eq,Int.natCast_add]
  omega


theorem gains_enough {N : ℕ} (hN : 0 < N) (p t : Duo) (ht : t.good)
    (s u : Bool) (det : Band) {a b g : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hg : g ≤ N) :
    Enough (padding N p) (gains N p t (s == u) det a b g)
      (fromSlabI true N (p.val s) (t.val u) det.val p.x.val p.y.val a b g) := by
  have hu := axis_val hN p t ht s u det
  have e (δ : Bool) :
      translated (padding N p) (measuredI true N (p.val s) (t.val u) det.val
        (signedI δ p.x.val) (N-a) (N-b) (N-g)) =
      (axis (padding N p) N p t (s == u) det p.x δ (N -ₙ a) (N -ₙ b) (N -ₙ g)).val := by
    rw [← hu,Nat.sub_eq,Nat.sub_eq,Nat.sub_eq,Int.natCast_sub ha,Int.natCast_sub hb,
      Int.natCast_sub hg]
  exact combine_enough _ _ _ _ _ _ _ _ _ _ _ _ _
    (hu p.x true N N N _) (hu p.x false N N N _) (e true) (e false)
    (hu p.y true N N N _) (hu p.y false N N N _)
    (lower_kept hN p s _ _ _) (lower_kept hN p s _ _ _)

