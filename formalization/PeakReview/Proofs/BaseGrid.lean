module

public import PeakReview.Proofs.OldGrid

/-! Shared bounds on the three actual difference families at both evaluation vectors. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g u l E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

structure Base where
  d : ℕ
  z : Ray
  v : Ray
  a : ZI
  b : ZI
  g : ℤ

namespace Base
variable (W : Base)

def A := N₀-W.a.lo/2
def B := N₀-W.b.lo/2
def top := N₀+W.z.x.hi+W.z.y.hi
def m := min N₀ (roundUp (W.top-W.v.x.lo) 2)
def n₂ := min N₀ (roundUp (W.top-W.v.y.lo) 2)
def mr := W.m-W.g/2

structure Valid (W : Base) (H : Later) : Prop where
  domain : termDomain W.d H
  hz : rayIn N₀ W.z H.z
  hv : rayIn N₀ W.v H.v
  ha : magIn N₀ W.a H.a
  hb : magIn N₀ W.b H.b
  ha' : W.a.hi ≤ N₀
  hb' : W.b.hi ≤ N₀
  hg : 0 ≤ W.g ∧ (W.g:ℝ) ≤ N₀*H.g

namespace Valid

variable {W : Base} (h : W.Valid H)
include h

theorem realData : Data W.d H := data h.domain

theorem top_hi : (N₀:ℝ)*(1+oneNorm H.z) ≤ W.top := box_up tpos h.hz le_rfl

theorem A_hi : (N₀:ℝ)*(1-H.a/2) ≤ W.A := comp_half tpos h.ha.2.1
theorem B_hi : (N₀:ℝ)*(1-H.b/2) ≤ W.B := comp_half tpos h.hb.2.1

theorem m_hi : (N₀:ℝ)*widthZ H 0 ≤ W.m := by
  rw [widthZ,mul_min_of_nonneg _ _ (num tpos).le]
  unfold Base.m
  rw [Int.cast_min]
  exact min_le_min (mul_one _).le (half_up (diff_up h.top_hi h.hv.2.1.2.1))

theorem n_hi : (N₀:ℝ)*widthZ H 1 ≤ W.n₂ := by
  rw [widthZ,mul_min_of_nonneg _ _ (num tpos).le]
  unfold Base.n₂
  rw [Int.cast_min]
  exact min_le_min (mul_one _).le (half_up (diff_up h.top_hi h.hv.2.2.2.1))

theorem mr_hi : (N₀:ℝ)*(widthZ H 0-H.g/2) ≤ W.mr :=
  diff_up h.m_hi (by linarith only [half_down h.hg.2])

theorem g_hi : (N₀:ℝ)*H.g ≤ W.m :=
  (mul_le_mul_of_nonneg_left (laterWidths _ _ h.domain).1 (num tpos).le).trans h.m_hi

theorem width_guard : W.g ≤ W.m ∧ 0 ≤ W.n₂ := by
  have h₀ := h.realData.width_z 1 _ h.realData.single_l _ h.realData.single_l
  exact ⟨Int.cast_le.mp (h.hg.2.trans h.g_hi),up_nonneg tpos
    ((div_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans h₀) h.n_hi⟩

end Valid
end Base

structure Panel where
  w : Base
  L : Ray
  det : ZI

namespace Panel
variable (U : Panel)

def slab (m A B : ℤ) := slabBound N₀ 1 U.L U.w.z U.det.hi m A B
def rawF := U.slab U.w.m N₀ N₀
def rawS := U.slab U.w.n₂ N₀ N₀
def rawP := U.slab U.w.mr U.w.A U.w.B
def vals := fromSlabI false N₀ U.L U.w.z U.det U.w.v.x U.w.v.y U.w.a.lo U.w.b.lo U.w.g
def first := if U.w.d = 2 then olderI U.L U.w.z U.det.hi U.w.v.x.lo U.w.g N₀ N₀ U.rawF false
  else min U.rawF U.vals.r
def second := if U.w.d = 2 then olderI U.L U.w.z U.det.hi U.w.v.y.lo 0 N₀ N₀ U.rawS false
  else min U.rawS U.vals.s
def star := if U.w.d = 2 then olderI U.L U.w.z U.det.hi U.w.v.x.lo U.w.g U.w.A U.w.B U.rawP true
  else min U.rawP U.vals.half

structure Valid (U : Panel) (H : Later) (x : Point) : Prop where
  base : U.w.Valid H
  hx : rayIn N₀ U.L x
  ht : magIn N₀ U.det |cross x H.z|
  box : oneNorm x ≤ 50

