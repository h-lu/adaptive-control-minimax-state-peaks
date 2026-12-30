module

public import PeakReview.Proofs.FastLow

/-! Expose the natural operations directly in the high test with its two guarded early exits. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace FastBox

namespace Direct

local infixl:65 " ⊞ " => plus
local infixl:65 " ⊟ " => minus
local infixl:70 " ⊠ " => times
local infixl:70 " ⊘ " => over
local infix:50 " ≼ " => leQ
local infix:50 " ≺ " => ltQ


structure Upper where
  c : Rect 4

namespace Upper

variable (B : Upper)

def f := (B.c 0).lo
def F := (B.c 0).hi
def e := (B.c 1).lo
def E := (B.c 1).hi
def s := (B.c 2).lo
def S₀ := (B.c 2).hi
def t := (B.c 3).lo
def H₀ := (B.c 3).hi
def T : Fr := 2 ⊞ 2 ⊠ (4 ⊘ 3)
def P₀ : Fr := 1 ⊞ (4 ⊘ 3) ⊠ T
def S₁ := if 0 ≺ B.f then lower B.S₀ ((T ⊟ B.e ⊠ B.t) ⊘ B.f) else B.S₀
def H := if 0 ≺ B.e then lower B.H₀ ((T ⊟ B.f ⊠ B.s) ⊘ B.e) else B.H₀
def h := if 1 ≼ 2 ⊠ B.e then 1 ⊘ B.e ⊟ B.f else 0
def Z := phi (4 ⊘ 3 ⊠ B.h)
def S := if 1 ≼ 2 ⊠ B.e then lower B.S₁ B.Z else
    if 1 ≼ 2 ⊠ B.f then lower B.S₁ (phi (4 ⊘ 3 ⊠ (2 ⊟ B.f)) ⊞ 4 ⊘ 3 ⊠ P₀ ⊠ (1 ⊟ 2 ⊠ B.e)) else B.S₁
def before := if 1 ≼ 2 ⊠ B.e then 4 ⊘ 3 ⊠ B.Z else 4 ⊘ 3 ⊠ P₀
def M₀ := if 0 ≺ B.f then lower B.before ((P₀ ⊟ B.s) ⊘ (2 ⊠ B.f)) else B.before
def N₀ := if 0 ≺ B.e then lower (4 ⊘ 3 ⊠ P₀) ((P₀ ⊟ B.s) ⊘ (2 ⊠ B.e)) else 4 ⊘ 3 ⊠ P₀
def zeta (M : Fr) := B.h ⊟ (B.s ⊟ 1) ⊘ M

def shrinkN (M : Fr) := if 1 ≺ 2 ⊠ B.e then lower B.N₀ ((1 ⊞ M ⊟ B.s) ⊘ (2 ⊠ B.e ⊟ 1)) else B.N₀
def x := 4 ⊘ 3 ⊠ (1 ⊘ B.e ⊟ B.f)
def better (M : Fr) := lower M (4 ⊘ 3 ⊠ phi (4 ⊘ 3 ⊠ (1 ⊘ (2 ⊠ B.e) ⊟ B.f)))

def j₀ (M : Fr) := Direct.upper 0 (Direct.upper (B.s ⊟ 1 ⊞ lower 0 ((2 ⊠ B.f ⊟ 1) ⊠ M)) (B.t ⊟ 1 ⊟ M))
def j (M : Fr) := if 1 ≼ 2 ⊠ B.f then Direct.upper (B.j₀ M)
    ((B.s ⊟ 1 ⊞ (2 ⊠ B.f ⊟ 1) ⊠ (B.t ⊟ 1)) ⊘ (2 ⊠ B.f)) else B.j₀ M
def u (M : Fr) := lower (3 ⊘ 4) (Direct.upper 0 (B.j M ⊟ 4 ⊘ 3) ⊘ ((4 ⊘ 3) ⊠ (4 ⊘ 3)))
def z (M : Fr) := M ⊟ lower (B.u M ⊠ B.j M) (B.u M ⊠ M ⊘ (1 ⊞ B.u M))
def rate (M N : Fr) := lower (B.s ⊘ M) (B.t ⊘ N)
def w := lower (3 ⊘ 4) (Direct.upper 0 (B.t ⊟ 1) ⊘ (4 ⊘ 3))
def L₀ (M N : Fr) := Direct.upper (Direct.upper 0 (B.rate M N ⊠ (B.t ⊟ 1)))
    (Direct.upper (B.s ⊠ (B.s ⊞ B.t ⊟ 2 ⊟ 2 ⊠ (1 ⊟ B.e) ⊠ N) ⊘ (2 ⊠ M)) (lower (B.t ⊠ B.w) (B.s ⊠ B.w ⊘ (1 ⊞ B.w))))
def b (M N : Fr) := if B.z M ≺ B.t ⊟ 1 then N else B.j M
def L (M N : Fr) := if 0 ≺ B.b M N then
    Direct.upper (B.L₀ M N) (B.t ⊠ (B.b M N ⊞ B.t ⊟ 1 ⊟ B.z M) ⊘ (2 ⊠ B.b M N)) else B.L₀ M N
def g := 3 ⊘ 4 ⊞ B.F ⊠ B.S
def y := B.e ⊠ B.t
def Y := B.E ⊠ B.H
def val (loss : Fr) := lower T (B.S ⊞ B.H ⊟ loss)
def upper := if 0 ≺ B.t then lower B.E (B.g ⊘ B.t) else B.E
def quadratic (cap : Fr) := lower (cap ⊠ (B.g ⊟ B.y))
    (lower (quad B.g B.S cap) (quad (B.g ⊞ B.Y) (2 ⊠ B.s) cap))
def tight (cap : Fr) := if 0 ≺ B.s ∧ B.g ≼ 2 ⊠ B.y ⊞ B.Y then
    lower (B.quadratic cap) ((B.g ⊟ B.y) ⊠ (B.y ⊞ B.Y) ⊘ (2 ⊠ B.s)) else B.quadratic cap
def pass (loss cap : Fr) : Bool :=
  decide (B.F ⊠ B.g ⊞ B.E ⊠ (3 ⊘ 4 ⊞ B.S) ⊞ (1 ⊟ B.F) ⊠ lower B.g B.Y ⊟ B.e ⊠ loss ≼ 2 ⊞ 2 ⊠ (3 ⊘ 4) ∨
    B.tight cap ⊞ B.E ⊠ (3 ⊘ 4 ⊞ B.val loss) ≼ 2 ⊞ 2 ⊠ (3 ⊘ 4))
def μ := (B.s ⊟ 1) ⊘ B.h
def aligned (M N : Fr) := Direct.upper (B.L M N) (B.rate M N ⊠ (2 ⊠ B.f ⊠ B.μ ⊞ B.s ⊟ 2 ⊟ B.H) ⊘ 2)
def opposite := lower B.F (B.Z ⊘ (B.s ⊠ B.μ))

def last (M N : Fr) : Option HighClose :=
  if B.g ≺ B.y then some .large
  else if B.S ≼ 1 then some .small
  else if 249 ⊘ 250 ≼ lower B.f B.e then some .corner
  else if B.pass (B.L M N) B.F then some .direct
  else if 1 ≼ 2 ⊠ B.e ∧ 1 ≺ B.s ∧ 0 ≺ B.h then
    if B.pass (B.aligned M N) B.F && B.pass (B.L M N) B.opposite then some .signed else none
  else none

def finish (M N : Fr) : Option HighClose :=
  if N ≺ B.j M then some .empty
  else if 3 ⊘ 4 ⊞ B.f ⊠ B.s ≼ B.Y then
    if 2 ≺ B.E ⊠ B.val (B.L M N) ⊟ (2 ⊟ B.E) ⊠ Direct.upper (3 ⊘ 4) (B.y ⊟ B.F ⊠ B.S) ∨
      2 ⊠ (2 ⊞ 2 ⊠ (3 ⊘ 4)) ≺ (B.E ⊞ B.upper) ⊠ (3 ⊘ 4 ⊞ B.val (B.L M N)) then none
    else B.last M N
  else B.last M N

def padded (M N : Fr) := B.finish (Direct.upper M (1 ⊘ 1000000)) (Direct.upper N (1 ⊘ 1000000))

def tail (M : Fr) : Option HighClose :=
  let N := B.shrinkN M
  if M ≺ 0 ∨ N ≺ 0 then some .empty
  else if 1 ≼ 2 ⊠ B.f ∧ 1 ≼ 3 ⊠ B.e ∧ 2 ⊠ B.e ≺ 1 then
    if B.x ≼ 3 ∧ phi B.x ≺ B.s ∧ 1 ⊞ (1 ⊟ B.f) ⊠ M ⊞ (1 ⊘ 2 ⊟ B.e) ⊠ N ≺ B.s then B.padded (B.better M) N
    else B.padded M N
  else B.padded M N

def iterate (M : Fr) (k : Fr → Option HighClose) : Option HighClose :=
  if M ≼ 0 then some .empty
  else if B.zeta M ≺ 0 then some .empty
  else if B.zeta M ≺ 3 ⊘ 4 then k (lower M (4 ⊘ 3 ⊞ 4 ⊘ 3 ⊠ (4 ⊘ 3) ⊠ B.zeta M))
  else k M

def accept : Option HighClose :=
  if T ≺ B.f ⊠ B.s ⊞ B.e ⊠ B.t then some .old
  else if B.S ≺ B.s ∨ B.H ≺ B.t then some .state
  else if 1 ≼ 2 ⊠ B.e ∧ 1 ≺ B.s then
    B.iterate B.M₀ (fun M => B.iterate M B.tail)
  else B.tail B.M₀


end Upper

def topTest (c : Rect 4) := (Upper.mk c).accept.isSome

namespace Upper

def base (B : Upper) : FastBox.Upper := ⟨B.c⟩

variable (B : Upper)

theorem eq_f : B.f = B.base.f := by rfl

theorem eq_F : B.F = B.base.F := by rfl

theorem eq_e : B.e = B.base.e := by rfl

theorem eq_E : B.E = B.base.E := by rfl

theorem eq_s : B.s = B.base.s := by rfl

theorem eq_S₀ : B.S₀ = B.base.S₀ := by rfl

theorem eq_t : B.t = B.base.t := by rfl

theorem eq_H₀ : B.H₀ = B.base.H₀ := by rfl

theorem eq_T : T = FastBox.Upper.T := by rfl

theorem eq_P₀ : P₀ = FastBox.Upper.P₀ := by rfl

theorem eq_S₁ : B.S₁ = B.base.S₁ := by
  simp only [S₁,FastBox.Upper.S₁,eq_f,eq_S₀,eq_e,eq_t]
  rfl

theorem eq_H : B.H = B.base.H := by
  simp only [H,FastBox.Upper.H,eq_e,eq_H₀,eq_f,eq_s]
  rfl

theorem eq_h : B.h = B.base.h := by
  simp only [h,FastBox.Upper.h,eq_e,eq_f]
  rfl

theorem eq_Z : B.Z = B.base.Z := by
  simp only [Z,FastBox.Upper.Z,eq_h]
  rfl

theorem eq_S : B.S = B.base.S := by
  simp only [S,FastBox.Upper.S,eq_e,eq_S₁,eq_Z,eq_f]
  rfl

theorem eq_before : B.before = B.base.before := by
  simp only [before,FastBox.Upper.before,eq_e,eq_Z]
  rfl

theorem eq_M₀ : B.M₀ = B.base.M₀ := by
  simp only [M₀,FastBox.Upper.M₀,eq_f,eq_before,eq_s]
  rfl

theorem eq_N₀ : B.N₀ = B.base.N₀ := by
  simp only [N₀,FastBox.Upper.N₀,eq_e,eq_s]
  rfl

theorem eq_zeta : B.zeta = B.base.zeta := by
  funext M
  simp only [zeta,FastBox.Upper.zeta,eq_h,eq_s]
  rfl

theorem eq_shrinkN : B.shrinkN = B.base.shrinkN := by
  funext M
  simp only [shrinkN,FastBox.Upper.shrinkN,eq_e,eq_N₀,eq_s]
  rfl

theorem eq_x : B.x = B.base.x := by
  simp only [x,FastBox.Upper.x,eq_e,eq_f]
  rfl

theorem eq_better : B.better = B.base.better := by
  funext M
  simp only [better,FastBox.Upper.better,eq_e,eq_f]
  rfl

theorem eq_j₀ : B.j₀ = B.base.j₀ := by
  funext M
  simp only [j₀,FastBox.Upper.j₀,eq_s,eq_f,eq_t]
  rfl

theorem eq_j : B.j = B.base.j := by
  funext M
  simp only [j,FastBox.Upper.j,eq_f,eq_j₀,eq_s,eq_t]
  rfl

theorem eq_u : B.u = B.base.u := by
  funext M
  simp only [u,FastBox.Upper.u,eq_j]
  rfl

theorem eq_z : B.z = B.base.z := by
  funext M
  simp only [z,FastBox.Upper.z,eq_u,eq_j]
  rfl

theorem eq_rate : B.rate = B.base.rate := by
  funext M N
  simp only [rate,FastBox.Upper.rate,eq_s,eq_t]
  rfl

theorem eq_w : B.w = B.base.w := by
  simp only [w,FastBox.Upper.w,eq_t]
  rfl

theorem eq_L₀ : B.L₀ = B.base.L₀ := by
  funext M N
  simp only [L₀,FastBox.Upper.L₀,eq_rate,eq_t,eq_s,eq_e,eq_w]
  rfl

theorem eq_b : B.b = B.base.b := by
  funext M N
  simp only [b,FastBox.Upper.b,eq_z,eq_t,eq_j]
  rfl

theorem eq_L : B.L = B.base.L := by
  funext M N
  simp only [L,FastBox.Upper.L,eq_b,eq_L₀,eq_t,eq_z]
  rfl

theorem eq_g : B.g = B.base.g := by
  simp only [g,FastBox.Upper.g,eq_F,eq_S]
  rfl

theorem eq_y : B.y = B.base.y := by
  simp only [y,FastBox.Upper.y,eq_e,eq_t]
  rfl

theorem eq_Y : B.Y = B.base.Y := by
  simp only [Y,FastBox.Upper.Y,eq_E,eq_H]
  rfl

theorem eq_val : B.val = B.base.val := by
  funext loss
  simp only [val,FastBox.Upper.val,eq_S,eq_H]
  rfl

theorem eq_upper : B.upper = B.base.upper := by
  simp only [upper,FastBox.Upper.upper,eq_t,eq_E,eq_g]
  rfl

theorem eq_quadratic : B.quadratic = B.base.quadratic := by
  funext cap
  simp only [quadratic,FastBox.Upper.quadratic,eq_g,eq_y,eq_S,eq_Y,eq_s]
  rfl

theorem eq_tight : B.tight = B.base.tight := by
  funext cap
  simp only [tight,FastBox.Upper.tight,eq_s,eq_g,eq_y,eq_Y,eq_quadratic]
  rfl

theorem eq_pass : B.pass = B.base.pass := by
  funext loss cap
  simp only [pass,FastBox.Upper.pass,eq_F,eq_g,eq_E,eq_S,eq_Y,eq_e,eq_tight,eq_val]
  rfl

theorem eq_μ : B.μ = B.base.μ := by
  simp only [μ,FastBox.Upper.μ,eq_s,eq_h]
  rfl

theorem eq_aligned : B.aligned = B.base.aligned := by
  funext M N
  simp only [aligned,FastBox.Upper.aligned,eq_L,eq_rate,eq_f,eq_μ,eq_s,eq_H]
  rfl

theorem eq_opposite : B.opposite = B.base.opposite := by
  simp only [opposite,FastBox.Upper.opposite,eq_F,eq_Z,eq_s,eq_μ]
  rfl

theorem eq_last : B.last = B.base.last := by
  funext M N
  simp only [last,FastBox.Upper.last,eq_g,eq_y,eq_S,eq_f,eq_e,eq_pass,eq_L,eq_F,eq_s,eq_h,eq_aligned,eq_opposite]
  rfl

theorem eq_finish : B.finish = B.base.finish := by
  funext M N
  simp only [finish,FastBox.Upper.finish,eq_j,eq_f,eq_s,eq_Y,eq_E,eq_val,eq_L,eq_y,eq_F,eq_S,eq_upper,eq_last]
  rfl

theorem eq_padded : B.padded = B.base.padded := by
  funext M N
  simp only [padded,FastBox.Upper.padded,eq_finish]
  rfl

theorem eq_tail : B.tail = B.base.tail := by
  funext M
  simp only [tail,FastBox.Upper.tail,eq_shrinkN,eq_f,eq_e,eq_x,eq_s,eq_padded,eq_better]
  rfl

theorem eq_iterate : B.iterate = B.base.iterate := by
  funext M k
  simp only [iterate,FastBox.Upper.iterate,eq_zeta]
  rfl

theorem eq_accept : B.accept = B.base.accept := by
  simp only [accept,FastBox.Upper.accept,eq_f,eq_s,eq_e,eq_t,eq_S,eq_H,eq_iterate,eq_M₀,eq_tail]
  rfl

end Upper

theorem top_eq : topTest = hiTest := by
  funext c
  rw [topTest,Upper.eq_accept]
  rfl

def high : FastBox.Task 4 := ⟨topTest,highAxes,top⟩

theorem high_result (h : high.ok) : Claim.highTree := by
  change covered topTest highAxes top at h
  rw [top_eq] at h
  exact from_top h

