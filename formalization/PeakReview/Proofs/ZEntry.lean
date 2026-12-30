module

public import PeakReview.Proofs.OrientedGap

/-! The reciprocal upper bounds in the two regimes. A cut of the parameter preserves a definite gap to a bound obtained from an input lower endpoint. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Pressure

open Check E7 Depth Mesh.Normal
local notation "N₀" => tScale

variable {i : Fin 32} {c t u y : Cell 9} {P Q R : Ray} {A B X Y Z C D : ZI}
  {a b x w r m lo hi : ℤ} {s f : Bool}


def area (i : Fin 32) : ℤ := if i.val/8 = 2 then 3*N₀*N₀ else N₀*N₀
def span (i : Fin 32) (q : ZI) := if i.val/8 = 2 then 2*N₀-q.hi else q.lo
def cap (i : Fin 32) (q : ZI) := roundUp (area i) (span i q)
def large (i : Fin 32) : ℤ := if i.val/8 = 2 then 2*N₀-4 else N₀+10
def norm (i : Fin 32) (q : ZI) := if i.val/8 = 2 then N₀*N₀/q.hi else N₀

theorem descend_ceil {u v a b : ℤ} (ha : 0 < a) (hb : a ≤ b) (hu : 0 < u)
    (h : u ≤ roundUp v b) :
    u ≤ roundUp v a := by
  have hf := mul_le_mul_of_nonneg_right (sub_le_sub_right h 1) (ha.trans_le hb).le
  have hl' := (mul_le_mul_of_nonneg_left hb (show 0 ≤ u-1 by omega)).trans_lt
    (hf.trans_lt ((outward v b (ha.trans_le hb)).2.2.1))
  have hh := (outward v a ha).2.2.2
  have := lt_of_mul_lt_mul_right (hl'.trans_le hh) ha.le
  omega

structure Entry (i : Fin 32) (c : Cell 9) (P : Ray) (q : ZI) : Prop where
  fixed : span i q = span i (c 8)
  top : P = minNormI (limitRay (initZ i c) (cap i (c 8))) (norm i (c 8))
  dual : ∀ s : Bool, 0 < (c (coord s)).lo →
    span i q+length q ≤ roundUp (area i) (c (coord s)).lo

theorem at_start (hi : middle i)
    (h : termStart (i.val/8) (initZ i c) (initV i c) (c 8) = some (P,Q,Z)) :
    Entry i c P Z := by
  rcases hi with hd|hd
  · rw [hd] at h
    simp only [termStart,show ¬(1:ℕ)=2 by decide,↓reduceIte] at h
    obtain ⟨_,h⟩ := keepGuard.mp h
    obtain ⟨_,h⟩ := keepGuard.mp h
    rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    constructor
    · simp only [span,hd,show ¬(1:ℕ)=2 by decide,↓reduceIte,capI]
      split <;> rfl
    · simp only [cap,norm,span,area,hd,show ¬(1:ℕ)=2 by decide,↓reduceIte]
    intro s hs
    simp only [span,area,hd,show ¬(1:ℕ)=2 by decide,↓reduceIte,length,add_sub_cancel]
    let z := minNormI (limitRay (initZ i c) (roundUp (N₀*N₀) (c 8).lo)) N₀
    have hl : (c (coord s)).lo ≤ lower z := by
      have e : raySub (initZ i c) z := (subLimit ..).trans (subNorm ..)
      rw [←arm_init s i c]
      exact (arm_sub e s).1.trans (arm_le ..)
    have hp : 0 < lower z := hs.trans_le hl
    change (capI (if 0 < lower z then capI (c 8) (roundUp (N₀*N₀) (lower z)) else c 8) _).hi ≤ _
    rw [ite_eq_left hp]
    apply (min_le_left ..).trans
    apply (min_le_right ..).trans
    exact descend_ceil hs hl (show 0 < roundUp (N₀*N₀) (lower z) by
      have := (outward (N₀*N₀) _ hp).2.2.2
      exact pos_of_mul_pos_left (lt_of_lt_of_le (by decide) this) hp.le) le_rfl
  rw [hd] at h
  dsimp only [termStart,ite_true] at h
  obtain ⟨_,h⟩ := keepGuard.mp h
  obtain ⟨_,h⟩ := keepGuard.mp h
  obtain ⟨_,h⟩ := keepGuard.mp h
  rw [Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  constructor
  · simp only [span,hd,↓reduceIte,raiseI]
    split <;> rfl
  · simp only [cap,norm,area,span,hd,↓reduceIte,raiseI]
    split <;> rfl
  intro s hs
  have hl := arm_le (initZ i c) s
  rw [arm_init] at hl
  have hp := hs.trans_le hl
  have hq := descend_ceil hs hl (show 0 < roundUp (3*N₀*N₀) (lower (initZ i c)) by
    have := (outward (3*N₀*N₀) _ hp).2.2.2
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by decide) this) hp.le) le_rfl
  unfold lower at hp hq
  simp only [span,area,hd,↓reduceIte,length,ite_eq_left hp,raiseI]
  omega

