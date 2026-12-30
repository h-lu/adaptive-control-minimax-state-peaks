module

public import PeakReview.Proofs.LaneStage

/-! The final support estimates for each direction and each of the four test stages. -/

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


namespace Last
variable (u : Last n)
def xz := tighten u.x u.s.w.z u.s.w.a u.s.w.b u.s.q2 u.s.w.m (area u.x u.s.w.z)
def xv := tighten u.x u.s.w.v u.s.w.a u.s.w.b u.s.q2 u.h (area u.x u.s.w.v)
def two : Panel n := ⟨u.s.w,u.x,u.xz.abs⟩
def yhi := u.xv.abs.hi
def hr := u.h-u.s.r.half
def F₁ := min u.two.rawP (slab u.x u.s.w.v u.yhi u.hr u.s.w.A u.s.w.B)
def G₁ := min u.two.rawS (slab u.x u.s.w.v u.yhi u.w 1048576 1048576)

def both (f h m : Number n) := Number.choose (0 <ᵥ u.s.one.det.lo)
    (min f ((u.two.det.hi*h+u.yhi*m).ceil u.s.one.det.lo)) f
def F₂ := u.both (min u.F₁ u.two.star) u.hr u.s.w.mr
def G₂ := u.both (min u.G₁ u.two.second) u.w u.s.w.n₂
def useLine := line u.x u.s.w.v u.xz u.s.vz u.yhi
def second := u.useLine u.two.second u.s.w.n₂ 1048576 1048576 (u.x.y.lo-u.s.q.hi)
def G₃ := min u.G₂ (u.second true+u.second false)
def star := u.useLine u.two.star u.s.w.mr u.s.w.A u.s.w.B (u.x.x.lo-u.s.q.hi+(u.s.r.scale 3).half)
def free := u.useLine u.two.first u.s.w.m 1048576 1048576 (u.x.x.lo-u.s.q.hi+u.s.r)
def F₃ := min u.F₂ (max (u.star true+u.free false) (u.star false+u.free true))

@[simp] theorem xz_val : u.xz.get j = (u.get j).xz := by
  rw [xz,tight_val,area_val,Base.val_m];rfl
@[simp] theorem xv_val : u.xv.get j = (u.get j).xv := by
  rw [xv,tight_val,area_val];rfl
@[simp] theorem two_val : u.two.get j = (u.get j).two := by
  rw [two,Panel.get,abs_val,xz_val];rfl
@[simp] theorem yhi_val : u.yhi.val j = (u.get j).yhi := by
  rw [yhi,←hi_get,abs_val,xv_val];rfl
@[simp] theorem hr_val : u.hr.val j = (u.get j).hr := rfl
@[simp] theorem first_val : u.F₁.val j = (u.get j).F₁ := by
  rw [F₁,Number.val_min,Panel.rawP_val,two_val,slab_val,yhi_val];rfl
@[simp] theorem other_val : u.G₁.val j = (u.get j).G₁ := by
  rw [G₁,Number.val_min,Panel.rawS_val,two_val,slab_val,yhi_val];rfl

@[simp] theorem both_val (f h m : Number n) :
    (u.both f h m).val j = (u.get j).both (f.val j) (h.val j) (m.val j) := by
  simp only [both,pick_lt,Number.val_min,Number.val_ceil,Number.val_sum,Number.val_mul,
    yhi_val,←hi_get,←lo_get]
  change (if 0 < (u.s.vz.abs.get j).lo then
    min (f.val j) (roundUp ((u.xz.abs.get j).hi * h.val j + (u.get j).yhi * m.val j)
      (u.s.vz.abs.get j).lo) else f.val j) = _
  rw [abs_val,Stage.vz_val,abs_val,xz_val];rfl

@[simp] theorem double_val : u.F₂.val j = (u.get j).F₂ := by
  rw [F₂,both_val,Number.val_min,first_val,Panel.star_val,two_val,Base.val_mr];rfl
@[simp] theorem doubleG_val : u.G₂.val j = (u.get j).G₂ := by
  rw [G₂,both_val,Number.val_min,other_val,Panel.second_val,two_val,Base.val_n];rfl

theorem star_val (p : Bool) : (u.star p).val j = (u.get j).star p := by
  rw [star,useLine,line_val,xz_val,Stage.vz_val,yhi_val,Panel.star_val,two_val,Base.val_mr];rfl
theorem free_val (p : Bool) : (u.free p).val j = (u.get j).free p := by
  rw [free,useLine,line_val,xz_val,Stage.vz_val,yhi_val,Panel.first_val,two_val,Base.val_m];rfl
theorem second_val (p : Bool) : (u.second p).val j = (u.get j).second p := by
  rw [second,useLine,line_val,xz_val,Stage.vz_val,yhi_val,Panel.second_val,two_val,Base.val_n];rfl

@[simp] theorem f_val : u.F₃.val j = (u.get j).F₃ := by
  simp only [F₃,Number.val_min,double_val,Number.val_max,Number.val_sum,star_val,free_val]
  rfl
@[simp] theorem g_val : u.G₃.val j = (u.get j).G₃ := by
  simp only [G₃,Number.val_min,doubleG_val,Number.val_sum,second_val]
  rfl

