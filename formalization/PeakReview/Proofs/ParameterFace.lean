module

public import PeakReview.Proofs.OpenCell

/-! The parameter interval is changed only at entry. A surviving tiny interval along a possible endpoint path must meet an explicit boundary of the domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Depth

open Check E7

local notation "N₀" => tScale
variable {i : Fin 32} {c t : Cell 9} {u : E7.Last} {d : ℕ} {s : E7.Stage}
  {P Q T P' Q' T' : Ray} {A B Z : ZI}


def upper (P : Ray) := max P.x.hi P.y.hi
def lower (P : Ray) := max P.x.lo P.y.lo

theorem afterTwo {Z' : ZI} (h : termStart 2 P Q Z = some (P',Q',Z'))
    (hs : length Z' < length Z) :
    (0 < lower P ∧ Z'.lo = 2*N₀-roundUp (3*N₀*N₀) (lower P)) ∨
    (0 < upper P ∧ Z'.lo = N₀*N₀ / upper P) := by
  dsimp only [termStart,ite_true] at h
  obtain ⟨hu,h⟩ := keepGuard.mp h
  obtain ⟨_,h⟩ := keepGuard.mp h
  obtain ⟨_,h⟩ := keepGuard.mp h
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,rfl⟩ := h
  dsimp only [length,raiseI,upper,lower] at hs ⊢
  split at hs
  next h => rw [ite_eq_left h]; dsimp only [raiseI] at hs ⊢; omega
  next h => rw [ite_eq_right h]; omega

theorem afterOne {Z' : ZI} (h : termStart 1 P Q Z = some (P',Q',Z'))
    (hs : length Z' < length Z) :
    (0 < lower P' ∧ Z'.hi = roundUp (N₀*N₀) (lower P')) ∨
    Z'.hi = 2*(upper Q'-N₀) := by
  simp only [termStart,show ¬ (1:ℕ)=2 by decide,↓reduceIte] at h
  obtain ⟨_,h⟩ := keepGuard.mp h
  obtain ⟨_,h⟩ := keepGuard.mp h
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  dsimp only [length,capI,upper,lower] at hs ⊢
  split at hs
  next h => rw [ite_eq_left h]; dsimp only at hs ⊢;omega
  next h => rw [ite_eq_right h]; omega

theorem lower_mono (h : raySub P Q) : lower P ≤ lower Q :=
  max_le_max h.1.1 h.2.1.1

theorem upper_mono (h : raySub P Q) : upper Q ≤ upper P :=
  max_le_max h.1.2 h.2.1.2

theorem subInitZ {x y : Cell 9} (i) (hs : subcell x y) :
    raySub (initZ i x) (initZ i y) :=
  ⟨⟨(hs 0).1,(hs 0).2.2⟩,⟨(hs 1).1,(hs 1).2.2⟩,rfl⟩

theorem subInitV {x y : Cell 9} (i) (hs : subcell x y) :
    raySub (initV i x) (initV i y) :=
  ⟨⟨(hs 2).1,(hs 2).2.2⟩,⟨(hs 3).1,(hs 3).2.2⟩,rfl⟩


theorem clampQ (h : clamped i t 8) :
    ∃ x y u, subcell (termRoot i) x ∧ Live i x y u ∧ subcell y t ∧
      length u.S.q < length (x 8) ∧ (t 8).hi-1 ≤ u.S.q.lo ∧ u.S.q.hi ≤ (t 8).lo+1 := by
  obtain ⟨x,y,hx,he,hy,ha,hb⟩ := h
  obtain ⟨u,hu⟩ := live he
  change 12 < 12*length (x 8) at ha
  change 12*length (y 8) ≤ 12 at hb
  have hh := hy 8
  rw [hu.q_eq] at hh hb
  refine ⟨x,y,u,hx,hu,hy,?_⟩
  unfold length at *
  omega

theorem extend_ceil {m a b k : ℤ} (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b)
    (hk : roundUp m a ≤ k) : m ≤ k*b := by
  have h := (outward m a ha).2.2.2.trans (mul_le_mul_of_nonneg_right hk ha.le)
  exact h.trans (mul_le_mul_of_nonneg_left hab (pos_of_mul_pos_left (hm.trans_le h) ha.le).le)

theorem faceTwo (hd : i.val / 8 = 2) (hc : clamped i t 8) :
    3*N₀*N₀ ≤ (2*N₀-(t 8).hi+1)*lower (initZ i t) ∨
    ((t 8).hi-1)*upper (initZ i t) ≤ N₀*N₀ := by
  obtain ⟨x,y,u,hx,hu,hy,hl,h₀,_⟩ := clampQ hc
  obtain ⟨p,q,hs,_⟩ := hu.start
  rw [hd] at hs
  have hh := sub_trans hu.within (sub_trans hu.below hy)
  have hz := subInitZ i hh
  rcases afterTwo hs hl with ⟨ha,he⟩|⟨ha,he⟩
  · left
    exact extend_ceil (by decide) ha (lower_mono hz) (by omega)
  right
  have qp : 1 ≤ (termRoot i 8).lo := by
    change 1 ≤ (termQ (i.val/8)).lo
    rw [hd];decide
  have h₁ : 0 ≤ (t 8).hi-1 := by have := sub_trans hx hh 8;omega
  exact (mul_le_mul_of_nonneg_left (upper_mono hz) h₁).trans
    ((Int.le_ediv_iff_mul_le ha).mp (h₀.trans_eq he))

theorem faceOne (hd : i.val / 8 = 1) (hc : clamped i t 8) :
    N₀*N₀ ≤ ((t 8).lo+1)*lower (initZ i t) ∨
    2*(upper (initV i t)-N₀) ≤ (t 8).lo+1 := by
  obtain ⟨x,y,u,_,hu,hy,hl,_,h₁⟩ := clampQ hc
  obtain ⟨p,q,hs,hp,hq⟩ := hu.start
  rw [hd] at hs
  have hh := sub_trans hu.below hy
  rcases afterOne hs hl with ⟨ha,he⟩|he
  · left
    have h : lower u.S.w.z ≤ lower (initZ i t) :=
      lower_mono (P := initZ i (current u)) (subInitZ i hh)
    exact extend_ceil (by decide) ha ((lower_mono hp).trans h) (he ▸ h₁)
  right
  have h : upper (initV i t) ≤ upper u.S.w.v :=
    upper_mono (P := initV i (current u)) (subInitV i hh)
  have := upper_mono hq
  omega

