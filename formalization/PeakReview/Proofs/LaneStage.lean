module

public import PeakReview.Proofs.LanePanel

/-! Transition to the final observation, including both previous direction estimates. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} 

open scoped BatchOp

variable {i : Fin 32} {c t : Cell 9}


structure Stage (n : ℕ) where
  w : Base n
  q : Band n
  r : Number n

namespace Stage
variable (u : Stage n)
def get (j : ℕ) : E7.Stage := ⟨u.w.get j,u.q.get j,u.r.val j⟩
def q2 := (u.q.hi*u.q.hi).up
def vz := tighten u.w.v u.w.z u.w.a u.w.b u.q.hi u.w.m (area u.w.v u.w.z)
def one : Panel n := ⟨u.w,u.w.v,u.vz.abs⟩
def firstCap (p : Pair n) := if u.w.d=2 then p.x else p.x.cap (u.q.hi-u.r+u.one.vals.bias)
def capX (p : Pair n) : Pair n :=
  ⟨(u.firstCap p).cap (min (u.one.star+u.q.hi-(u.r.scale 3).half)
    (u.one.first+u.q.hi-u.r.scale 2)),p.y.cap (u.one.second+u.q.hi),p.pos⟩
def h (p : Pair n) := min u.q.hi (u.one.first+u.q.hi-p.x.lo).mean
def width (p : Pair n) := min u.q.hi (u.one.second+u.q.hi-p.y.lo).mean
def s (p : Pair n) := proj p u.w.a u.w.b

@[simp] theorem q2_val : u.q2.val j = (u.get j).q2 := rfl
@[simp] theorem vz_val : u.vz.get j = (u.get j).vz := by
  rw [vz,tight_val,Base.val_m,area_val];rfl
@[simp] theorem one_val : u.one.get j = (u.get j).one := by
  rw [one,Panel.get,abs_val,vz_val];rfl
@[simp] theorem first_val (p : Pair n) :
    (u.firstCap p).get j = (u.get j).firstCap (p.get j) := by
  simp only [firstCap,cond_val,cap_val,Number.val_sum,Panel.val_bias,one_val]
  rfl
@[simp] theorem cap_val' (p : Pair n) :
    (u.capX p).get j = (u.get j).capX (p.get j) := by
  simp only [capX,Pair.get,cap_val,first_val,Number.val_min,Number.val_diff,Number.val_sum,
    Panel.star_val,Panel.first_val,Panel.second_val,one_val]
  rfl
@[simp] theorem h_val (p : Pair n) :
    (u.h p).val j = (u.get j).width₁ (p.get j) := by
  rw [h,Number.val_min,Number.val_mean,Number.val_diff,Number.val_sum,Panel.first_val,one_val]
  rfl
@[simp] theorem width_val (p : Pair n) :
    (u.width p).val j = (u.get j).width₂ (p.get j) := by
  rw [width,Number.val_min,Number.val_mean,Number.val_diff,Number.val_sum,Panel.second_val,one_val]
  rfl
@[simp] theorem s_val (p : Pair n) :
    (u.s p).val j = (u.get j).projX (p.get j) := proj_val _ _ _ (u.get j).q2 _

end Stage

structure Last (n : ℕ) where
  s : Stage n
  x : Pair n
  h : Number n
  w : Number n
  z : Number n

def Last.get (u : Last n) (j : ℕ) : E7.Last :=
  ⟨u.s.get j,u.x.get j,u.h.val j,u.w.val j,u.z.val j⟩

def Stage.final (u : Stage n) (p : Pair n) : Last n := ⟨u,p,u.h p,u.width p,u.s p⟩

@[simp] theorem final_val (u : Stage n) (p : Pair n) :
    (u.final p).get j = (u.get j).final (p.get j) := by
  rw [Stage.final,Last.get,Stage.h_val,Stage.width_val,Stage.s_val];rfl

