module

public import PeakReview.Proofs.LaneDirected

/-! Two families of upper supports on a fixed older observation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Lanes

open scoped LaneOp

variable {x y z a b k j : ℕ} {f g h : ℕ → ℕ}

open scoped BatchOp

variable {i : Fin 32} {c t : Cell 9}


structure Base (n : ℕ) where
  d : ℕ
  z : Pair n
  v : Pair n
  a : Band n
  b : Band n
  g : Number n

namespace Base
variable (w : Base n)

def get (j : ℕ) : E7.Base :=
  ⟨w.d,w.z.get j,w.v.get j,w.a.get j,w.b.get j,w.g.val j⟩
def A := 1048576-w.a.lo.half
def B := 1048576-w.b.lo.half
def top := 1048576+w.z.x.hi+w.z.y.hi
def m := min 1048576 (w.top-w.v.x.lo).mean
def n₂ := min 1048576 (w.top-w.v.y.lo).mean
def mr := w.m-w.g.half

@[simp] theorem val_A : w.A.val j = (w.get j).A := rfl
@[simp] theorem val_B : w.B.val j = (w.get j).B := rfl
@[simp] theorem val_top : w.top.val j = (w.get j).top := rfl
@[simp] theorem val_m : w.m.val j = (w.get j).m := by
  unfold m E7.Base.m; rw [Number.val_min];rfl
@[simp] theorem val_n : w.n₂.val j = (w.get j).n₂ := by
  unfold n₂ E7.Base.n₂;rw [Number.val_min];rfl
@[simp] theorem val_mr : w.mr.val j = (w.get j).mr := by
  unfold mr E7.Base.mr;rw [Number.val_diff,val_m];rfl

end Base

structure Panel (n : ℕ) where
  w : Base n
  p : Pair n
  det : Band n

namespace Panel
variable (u : Panel n)

def get (j : ℕ) : E7.Panel := ⟨u.w.get j,u.p.get j,u.det.get j⟩
def rawF := slab u.p u.w.z u.det.hi u.w.m 1048576 1048576
def rawS := slab u.p u.w.z u.det.hi u.w.n₂ 1048576 1048576
def rawP := slab u.p u.w.z u.det.hi u.w.mr u.w.A u.w.B
def vals := fromSlab u.p u.w.z u.det u.w.v.x u.w.v.y u.w.a.lo u.w.b.lo u.w.g
def first := if u.w.d = 2 then older u.p u.w.z u.det.hi u.w.v.x.lo u.w.g 1048576 1048576 u.rawF false
  else min u.rawF u.vals.r
def second := if u.w.d = 2 then older u.p u.w.z u.det.hi u.w.v.y.lo 0 1048576 1048576 u.rawS false
  else min u.rawS u.vals.s
def star := if u.w.d = 2 then older u.p u.w.z u.det.hi u.w.v.x.lo u.w.g u.w.A u.w.B u.rawP true
  else min u.rawP u.vals.half

@[simp] theorem rawF_val : u.rawF.val j = (u.get j).rawF := by
  rw [rawF,slab_val,Base.val_m];rfl
@[simp] theorem rawS_val : u.rawS.val j = (u.get j).rawS := by
  rw [rawS,slab_val,Base.val_n];rfl
@[simp] theorem rawP_val : u.rawP.val j = (u.get j).rawP := by
  rw [rawP,slab_val,Base.val_mr];rfl
@[simp] theorem vals_val : u.vals.get j = (u.get j).vals := by
  rw [vals,from_val];rfl

@[simp] theorem val_r : u.vals.r.val j = (u.get j).vals.r :=
  congrArg BoundsI.r u.vals_val
@[simp] theorem val_s : u.vals.s.val j = (u.get j).vals.s :=
  congrArg BoundsI.s u.vals_val
@[simp] theorem val_half : u.vals.half.val j = (u.get j).vals.half :=
  congrArg BoundsI.half u.vals_val
@[simp] theorem val_both : u.vals.both.val j = (u.get j).vals.pairSum :=
  congrArg BoundsI.pairSum u.vals_val
@[simp] theorem val_bias : u.vals.bias.val j = (u.get j).vals.bias :=
  congrArg BoundsI.bias u.vals_val

@[simp] theorem first_val : u.first.val j = (u.get j).first := by
  simp only [first,Number.val_cond,older_val,Number.val_min,rawF_val,val_r]
  rfl
@[simp] theorem second_val : u.second.val j = (u.get j).second := by
  simp only [second,Number.val_cond,older_val,Number.val_min,rawS_val,val_s]
  rfl
@[simp] theorem star_val : u.star.val j = (u.get j).star := by
  simp only [star,Number.val_cond,older_val,Number.val_min,rawP_val,val_half]
  rfl

