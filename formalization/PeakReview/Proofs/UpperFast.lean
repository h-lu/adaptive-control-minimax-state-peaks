module

public import PeakReview.Proofs.FractionBox
public import PeakReview.Proofs.HighLoop

/-! Exact natural arithmetic for the positive-slope bounds and the two loss tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

open Plane.Coeff

structure Upper where
  c : Rect 4

namespace Upper

variable (B : Upper)

def ref : High.Box := ⟨read B.c⟩

def f := (B.c 0).lo
def F := (B.c 0).hi
def e := (B.c 1).lo
def E := (B.c 1).hi
def s := (B.c 2).lo
def S₀ := (B.c 2).hi
def t := (B.c 3).lo
def H₀ := (B.c 3).hi
def T : Fr := 2+2*(4/3)
def P₀ : Fr := 1+(4/3)*T
def S₁ := if 0 < B.f then min B.S₀ ((T-B.e*B.t)/B.f) else B.S₀
def H := if 0 < B.e then min B.H₀ ((T-B.f*B.s)/B.e) else B.H₀
def h := if 1 ≤ 2*B.e then 1/B.e-B.f else 0
def Z := phi (4/3*B.h)
def S := if 1 ≤ 2*B.e then min B.S₁ B.Z else
    if 1 ≤ 2*B.f then min B.S₁ (phi (4/3*(2-B.f))+4/3*P₀*(1-2*B.e)) else B.S₁
def before := if 1 ≤ 2*B.e then 4/3*B.Z else 4/3*P₀
def M₀ := if 0 < B.f then min B.before ((P₀-B.s)/(2*B.f)) else B.before
def N₀ := if 0 < B.e then min (4/3*P₀) ((P₀-B.s)/(2*B.e)) else 4/3*P₀
def zeta (M : Fr) := B.h-(B.s-1)/M

def shrinkN (M : Fr) := if 1 < 2*B.e then min B.N₀ ((1+M-B.s)/(2*B.e-1)) else B.N₀
def x := 4/3*(1/B.e-B.f)
def better (M : Fr) := min M (4/3*phi (4/3*(1/(2*B.e)-B.f)))

def j₀ (M : Fr) := max 0 (max (B.s-1+min 0 ((2*B.f-1)*M)) (B.t-1-M))
def j (M : Fr) := if 1 ≤ 2*B.f then max (B.j₀ M)
    ((B.s-1+(2*B.f-1)*(B.t-1))/(2*B.f)) else B.j₀ M
def u (M : Fr) := min (3/4) (max 0 (B.j M-4/3)/((4/3)*(4/3)))
def z (M : Fr) := M-min (B.u M*B.j M) (B.u M*M/(1+B.u M))
def rate (M N : Fr) := min (B.s/M) (B.t/N)
def w := min (3/4) (max 0 (B.t-1)/(4/3))
def L₀ (M N : Fr) := max (max 0 (B.rate M N*(B.t-1)))
    (max (B.s*(B.s+B.t-2-2*(1-B.e)*N)/(2*M)) (min (B.t*B.w) (B.s*B.w/(1+B.w))))
def b (M N : Fr) := if B.z M < B.t-1 then N else B.j M
def L (M N : Fr) := if 0 < B.b M N then
    max (B.L₀ M N) (B.t*(B.b M N+B.t-1-B.z M)/(2*B.b M N)) else B.L₀ M N
def g := 3/4+B.F*B.S
def y := B.e*B.t
def Y := B.E*B.H
def val (loss : Fr) := min T (B.S+B.H-loss)
def upper := if 0 < B.t then min B.E (B.g/B.t) else B.E
def quadratic (cap : Fr) := min (cap*(B.g-B.y))
    (min (quad B.g B.S cap) (quad (B.g+B.Y) (2*B.s) cap))
def tight (cap : Fr) := if 0 < B.s ∧ B.g ≤ 2*B.y+B.Y then
    min (B.quadratic cap) ((B.g-B.y)*(B.y+B.Y)/(2*B.s)) else B.quadratic cap
def pass (loss cap : Fr) : Bool :=
  decide (B.F*B.g+B.E*(3/4+B.S)+(1-B.F)*min B.g B.Y-B.e*loss ≤ 2+2*(3/4) ∨
    B.tight cap+B.E*(3/4+B.val loss) ≤ 2+2*(3/4))
def μ := (B.s-1)/B.h
def aligned (M N : Fr) := max (B.L M N) (B.rate M N*(2*B.f*B.μ+B.s-2-B.H)/2)
def opposite := min B.F (B.Z/(B.s*B.μ))

def last (M N : Fr) : Option HighClose :=
  if B.g < B.y then some .large
  else if B.S ≤ 1 then some .small
  else if 249/250 ≤ min B.f B.e then some .corner
  else if B.pass (B.L M N) B.F then some .direct
  else if 1 ≤ 2*B.e ∧ 1 < B.s ∧ 0 < B.h then
    if B.pass (B.aligned M N) B.F && B.pass (B.L M N) B.opposite then some .signed else none
  else none

def finish (M N : Fr) : Option HighClose :=
  if N < B.j M then some .empty
  else if 3/4+B.f*B.s ≤ B.Y then
    if 2 < B.E*B.val (B.L M N)-(2-B.E)*max (3/4) (B.y-B.F*B.S) ∨
      2*(2+2*(3/4)) < (B.E+B.upper)*(3/4+B.val (B.L M N)) then none
    else B.last M N
  else B.last M N

def padded (M N : Fr) := B.finish (max M (1/1000000)) (max N (1/1000000))

def tail (M : Fr) : Option HighClose :=
  let N := B.shrinkN M
  if M < 0 ∨ N < 0 then some .empty
  else if 1 ≤ 2*B.f ∧ 1 ≤ 3*B.e ∧ 2*B.e < 1 then
    if B.x ≤ 3 ∧ phi B.x < B.s ∧ 1+(1-B.f)*M+(1/2-B.e)*N < B.s then B.padded (B.better M) N
    else B.padded M N
  else B.padded M N

@[simp] theorem f_val : (B.f).val = B.ref.f := rfl

@[simp] theorem F_val : (B.F).val = B.ref.F := rfl

@[simp] theorem e_val : (B.e).val = B.ref.e := rfl

@[simp] theorem E_val : (B.E).val = B.ref.E := rfl

@[simp] theorem s_val : (B.s).val = B.ref.s := rfl

@[simp] theorem S₀_val : (B.S₀).val = B.ref.S₀ := rfl

@[simp] theorem t_val : (B.t).val = B.ref.t := rfl

@[simp] theorem H₀_val : (B.H₀).val = B.ref.H₀ := rfl

@[simp] theorem T_val : (T).val = High.Box.T := by
  simp [T,High.Box.T]

@[simp] theorem P₀_val : (P₀).val = High.Box.P₀ := by
  simp [P₀,High.Box.P₀]

@[simp] theorem S₁_val : (B.S₁).val = B.ref.S₁ := by
  simp [S₁,High.Box.S₁]

@[simp] theorem H_val : (B.H).val = B.ref.H := by
  simp [H,High.Box.H]

@[simp] theorem h_val : (B.h).val = B.ref.h := by
  simp [h,High.Box.h]

@[simp] theorem Z_val : (B.Z).val = B.ref.Z := by
  simp [Z,High.Box.Z]

@[simp] theorem S_val : (B.S).val = B.ref.S := by
  simp [S,High.Box.S]

@[simp] theorem before_val : (B.before).val = B.ref.before := by
  simp [before,High.Box.before]

@[simp] theorem M₀_val : (B.M₀).val = B.ref.M₀ := by
  simp [M₀,High.Box.M₀]

@[simp] theorem N₀_val : (B.N₀).val = B.ref.N₀ := by
  simp [N₀,High.Box.N₀]

@[simp] theorem zeta_val (M : Fr) : (B.zeta M).val = B.ref.zeta M.val := by
  simp [zeta,High.Box.zeta]

@[simp] theorem shrinkN_val (M : Fr) : (B.shrinkN M).val = B.ref.shrinkN M.val := by
  simp [shrinkN,High.Box.shrinkN]

@[simp] theorem x_val : (B.x).val = B.ref.x := by
  simp [x,High.Box.x]

@[simp] theorem better_val (M : Fr) : (B.better M).val = B.ref.better M.val := by
  simp [better,High.Box.better]

@[simp] theorem j₀_val (M : Fr) : (B.j₀ M).val = B.ref.j₀ M.val := by
  simp [j₀,High.Box.j₀]

@[simp] theorem j_val (M : Fr) : (B.j M).val = B.ref.j M.val := by
  simp [j,High.Box.j]

@[simp] theorem u_val (M : Fr) : (B.u M).val = B.ref.u M.val := by
  simp [u,High.Box.u,sq]

@[simp] theorem z_val (M : Fr) : (B.z M).val = B.ref.z M.val := by
  simp [z,High.Box.z]

@[simp] theorem rate_val (M N : Fr) : (B.rate M N).val = B.ref.rate M.val N.val := by
  simp [rate,High.Box.rate]

@[simp] theorem w_val : (B.w).val = B.ref.w := by
  simp [w,High.Box.w]

@[simp] theorem L₀_val (M N : Fr) : (B.L₀ M N).val = B.ref.L₀ M.val N.val := by
  simp [L₀,High.Box.L₀]

@[simp] theorem b_val (M N : Fr) : (B.b M N).val = B.ref.b M.val N.val := by
  simp [b,High.Box.b]

@[simp] theorem L_val (M N : Fr) : (B.L M N).val = B.ref.L M.val N.val := by
  simp [L,High.Box.L]

@[simp] theorem g_val : (B.g).val = B.ref.g := by
  simp [g,High.Box.g]

@[simp] theorem y_val : (B.y).val = B.ref.y := by
  simp [y,High.Box.y]

@[simp] theorem Y_val : (B.Y).val = B.ref.Y := by
  simp [Y,High.Box.Y]

@[simp] theorem val_val (loss : Fr) : (B.val loss).val = B.ref.val loss.val := by
  simp [val,High.Box.val]

@[simp] theorem upper_val : (B.upper).val = B.ref.upper := by
  simp [upper,High.Box.upper]

@[simp] theorem quadratic_val (cap : Fr) : (B.quadratic cap).val = B.ref.quadratic cap.val := by
  simp [quadratic,High.Box.quadratic]

@[simp] theorem tight_val (cap : Fr) : (B.tight cap).val = B.ref.tight cap.val := by
  simp [tight,High.Box.tight]

@[simp] theorem pass_val (loss cap : Fr) : B.pass loss cap = B.ref.pass loss.val cap.val := by
  simp [pass,High.Box.pass]

@[simp] theorem μ_val : (B.μ).val = B.ref.μ := by
  simp [μ,High.Box.μ]

@[simp] theorem aligned_val (M N : Fr) : (B.aligned M N).val = B.ref.aligned M.val N.val := by
  simp [aligned,High.Box.aligned]

@[simp] theorem opposite_val : (B.opposite).val = B.ref.opposite := by
  simp [opposite,High.Box.opposite]

@[simp] theorem last_val (M N : Fr) : B.last M N = B.ref.last M.val N.val := by
  simp [last,High.Box.last]

@[simp] theorem finish_val (M N : Fr) : B.finish M N = B.ref.finish M.val N.val := by
  simp [finish,High.Box.finish]

@[simp] theorem padded_val (M N : Fr) : B.padded M N = B.ref.padded M.val N.val := by
  simp [padded,High.Box.padded]

@[simp] theorem tail_val (M : Fr) : B.tail M = B.ref.tail M.val := by
  simp [tail,High.Box.tail]
