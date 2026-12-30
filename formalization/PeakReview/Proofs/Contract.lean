module

public import PeakReview.Proofs.RayValues

/-! The four successive projection cuts preserve the original real witness. -/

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

theorem mul_pair (h : magIn N X a) (h' : magIn N Y b) :
    (X.lo:ℝ)*Y.lo ≤ N*a*(N*b) ∧ (N:ℝ)*a*(N*b) ≤ X.hi*Y.hi :=
  ⟨mul_le_mul h.2.1 h'.2.1 (lo0 h') (mult0 h),
    mul_le_mul h.2.2 h'.2.2 (mult0 h') (hi0 h)⟩

theorem narrow (hn : 0 < N) (hx : magIn N X s) (ha : magIn N U a)
    (hy : magIn N Y t) (hb : magIn N V b)
    (hr : (N:ℝ)*|s*a-orient pos (t*b)| ≤ r) :
    magIn N (narrowI N X U Y V pos r) s ∧ sub X (narrowI N X U Y V pos r) := by
  have hp := mul_le_mul_of_nonneg_left hr (num hn).le
  rw [←mul_assoc,←abs_of_nonneg (mul_nonneg (num hn).le (num hn).le),←abs_mul,mul_sub,
    mul_mul_mul_comm (N:ℝ) (N:ℝ) s a] at hp
  let L := if pos ∧ 0 < U.hi then raiseI X ((Y.lo*V.lo-N*r)/U.hi) else X
  obtain ⟨hl,hl'⟩ : magIn N L s ∧ sub X L := by
    dsimp only [L]
    split
    · next h =>
      refine ⟨raise_mag hx (floor h.2 ?_),sub.raise _ _⟩
      simp only [Int.cast_sub,Int.cast_mul]
      rw [orient,ite_eq_left h.1,mul_mul_mul_comm (N:ℝ) (N:ℝ) t b] at hp
      linarith only [(mul_pair hy hb).1,(abs_le.mp hp).1,
        mul_le_mul_of_nonneg_left ha.2.2 (mult0 hx)]
    exact ⟨hx,sub.refl _⟩
  let k := if pos then Y.hi*V.hi else -(Y.lo*V.lo)
  change magIn N (if 0 < U.lo then capI L (roundUp (N*r+k) U.lo) else L) s ∧
    sub X (if 0 < U.lo then capI L (roundUp (N*r+k) U.lo) else L)
  split
  · next h =>
    refine ⟨cap_mag hl (ceil h ?_),hl'.trans (sub.cap _ _)⟩
    simp only [k,Int.cast_add,Int.cast_mul]
    have h₀ := mul_le_mul_of_nonneg_left ha.2.1 (mult0 hx)
    rw [orient] at hp
    split at hp
    · next he =>
      rw [ite_eq_left he,Int.cast_mul]
      rw [mul_mul_mul_comm (N:ℝ) (N:ℝ) t b] at hp
      linarith only [h₀,(abs_le.mp hp).2,(mul_pair hy hb).2]
    next he =>
      rw [ite_eq_right he,Int.cast_neg,Int.cast_mul]
      rw [mul_neg,mul_mul_mul_comm (N:ℝ) (N:ℝ) t b] at hp
      linarith only [h₀,(abs_le.mp hp).2,(mul_pair hy hb).1]
  exact ⟨hl,hl'⟩

theorem orient_flip (a b) (p : Bool) : |a-orient p b| = |b-orient p a| := by
  cases p
  · simp [orient,add_comm]
  exact abs_sub_comm _ _

def raySub (P Q : Ray) : Prop := sub P.x Q.x ∧ sub P.y Q.y ∧ Q.pos=P.pos

theorem contract (hn : 0 < N) (h : rayIn N P z) (ha : magIn N X a) (hb : magIn N Y b)
    (hr : (N:ℝ)*|planePair a b ⬝ᵥ z| ≤ r) :
    ∃ T C E, contractI N P X Y r = some (T,C,E) ∧ rayIn N T z ∧ magIn N C a ∧
      magIn N E b ∧ raySub P T ∧ sub X C ∧ sub Y E := by
  rw [proj_abs h] at hr
  have hr' := hr
  rw [mul_comm a,mul_comm b] at hr'
  obtain ⟨hx,sx⟩ := narrow hn h.2.1 ha h.2.2 hb hr'
  rw [orient_flip] at hr'
  obtain ⟨hy,sy⟩ := narrow hn h.2.2 hb hx ha hr'
  obtain ⟨hc,sc⟩ := narrow hn ha hx hb hy hr
  rw [orient_flip] at hr
  obtain ⟨he,se⟩ := narrow hn hb hy hc hx hr
  let x := narrowI N P.x X P.y Y P.pos r
  let y := narrowI N P.y Y x X P.pos r
  refine ⟨⟨x,y,P.pos⟩,_,_,?_,⟨show onRay P.pos z from h.1,hx,hy⟩,hc,he,⟨sx,sy,rfl⟩,sc,se⟩
  simp only [contractI,ok hx.2,ok hy.2,ok hc.2,ok he.2,guard]
  rfl

theorem projectionCuts : Claim.projectionCuts := by
  intro N p A B z a b r hn hp ha hb hr
  obtain ⟨T,C,E,he,ht,hc,hd,_⟩ := contract hn hp ha hb hr
  exact ⟨(projection hn hp ha hb hr).2,T,C,E,he,ht,hc,hd⟩

