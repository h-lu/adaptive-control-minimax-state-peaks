module

public meta import Lean.Elab.Term

/-!
# Regenerating the terminal input tables

Only the layout of successive batches is stored in the source. Each invocation
below emits a constructor and nine natural numbers. The initial cell is the
contraction of the indicated root. For a subsequent batch we take a contiguous
slice of the surviving children, with the lower children first in each parent
batch. The proposal code mirrors the integer program in Statement.lean, using
ordinary Lean arrays to avoid a native dependency on the mathematical library.
Lake can precompile this module independently. All operations on coordinates
retain unbounded Lean integers. The kernel checks are in the proof modules.

The boundary conditions here are only a way to predict which cells to propose.
The independent proof of each transition still uses Block.pass, including its
kernel check of both children and its check of every active coordinate. A bad
prediction can cause elaboration or that proof to fail. No theorem, equality or
proof of a Boolean result is generated here.
-/

public meta section
open Lean Elab Term

namespace StatePeaks.Proof.Mesh.Lanes.Source

structure ZI where
  lo : Int
  hi : Int


/-- Ceiling of an integer quotient with positive divisor. -/
def roundUp (x d : Int) := -((-x) / d)
/-- Interval after changing sign. -/
def negI (x : ZI) : ZI := ⟨-x.hi,-x.lo⟩
/-- Absolute-value interval, including zero when the signs straddle zero. -/
def absI (x : ZI) : ZI := ⟨max 0 (max x.lo (-x.hi)), max (-x.lo) x.hi⟩
/-- Outward numerator interval for a difference. -/
def minusI (x y : ZI) : ZI := ⟨x.lo-y.hi, x.hi-y.lo⟩
/-- Orient an interval according to a positive-sign flag. -/
def signedI (pos : Bool) (x : ZI) := if pos then x else negI x
/-- Reduce the upper endpoint to at most c. -/
def capI (x : ZI) (c : Int) : ZI := ⟨x.lo,min x.hi c⟩
/-- Increase the lower endpoint to at least c. -/
def raiseI (x : ZI) (c : Int) : ZI := ⟨max x.lo c,x.hi⟩
/-- Test that a closed integer interval has ordered endpoints. -/
def ordered (x : ZI) : Bool := decide (x.lo ≤ x.hi)
/-- Numerators for the nonnegative unit interval at scale N. -/
def unitI (N : Int) : ZI := ⟨0,N⟩

/-- One interval of integer numerators per real coordinate. -/
abbrev Cell (n : Nat) := Fin n → ZI
local instance : Inhabited ZI := ⟨⟨0,0⟩⟩

def nine (a b c d e f g h i : ZI) : Cell 9 :=
  let v := #[a,b,c,d,e,f,g,h,i]
  fun k => v[k.val]!

/-- Use the first maximum of the nine weighted integer widths. -/
def halves (c : Cell 9) : Option (Cell 9 × Cell 9) := Id.run do
  let w : Array Int := #[3,3,5,5,5,5,6,6,12]
  let width := fun j : Fin 9 => w[j.val]! * ((c j).hi - (c j).lo)
  let mut i : Fin 9 := 0
  for j in [1:9] do
    let j := Fin.ofNat 9 j
    if width i < width j then i := j
  let m := ((c i).lo + (c i).hi) / 2
  if (c i).lo < m && m < (c i).hi then
    return some ((fun j => if j == i then ⟨(c i).lo,m⟩ else c j),
                 (fun j => if j == i then ⟨m,(c i).hi⟩ else c j))
  return none

def posBit (j k : Nat) : Bool := (j / 2^k) % 2 == 0

/-- A pair of nonnegative magnitudes and the sign of the second coordinate
after reversing the vector, if necessary, to make the first nonnegative. -/
structure Ray where
  x : ZI
  y : ZI
  pos : Bool


/-- Enforce a lower bound on the larger magnitude where one coordinate is too small. -/
def minNormI (p : Ray) (m : Int) : Ray :=
  ⟨if p.y.hi < m then raiseI p.x m else p.x, if p.x.hi < m then raiseI p.y m else p.y, p.pos⟩

/-- Enforce a lower bound on the sum of two magnitudes. -/
def minSumI (p : Ray) (m : Int) : Ray :=
  ⟨raiseI p.x (m-p.y.hi), raiseI p.y (m-p.x.hi), p.pos⟩

/-- Test that both magnitude intervals are nonempty. -/
def rayOK (p : Ray) := ordered p.x && ordered p.y
/-- Narrow v using the absolute projection bound with magnitudes a, b, v, w. -/
def narrowI (N : Int) (v a w b : ZI) (pos : Bool) (r : Int) : ZI :=
  let t := if pos ∧ 0 < a.hi then raiseI v ((w.lo*b.lo-N*r)/a.hi) else v
  let k := if pos then w.hi*b.hi else -(w.lo*b.lo)
  if 0 < a.lo then capI t (roundUp (N*r+k) a.lo) else t

/-- Each of the four contractions sees all previous cuts. Empty means no strict
violation can survive this system of necessary inequalities. -/
def contractI (N : Int) (p : Ray) (a b : ZI) (r : Int) : Option (Ray × ZI × ZI) := do
  let x := narrowI N p.x a p.y b p.pos r
  guard (ordered x)
  let y := narrowI N p.y b x a p.pos r
  guard (ordered y)
  let c := narrowI N a x b y p.pos r
  guard (ordered c)
  let d := narrowI N b y c x p.pos r
  guard (ordered d)
  return (⟨x,y,p.pos⟩,c,d)

/-- Rounded range for an absolute projection with a known upper bound. -/
def projectionI (N : Int) (a b : ZI) (p : Ray) (limit : Int) : ZI :=
  let i : ZI := ⟨a.lo*p.x.lo,a.hi*p.x.hi⟩
  let j : ZI := ⟨b.lo*p.y.lo,b.hi*p.y.hi⟩
  let e := absI (minusI i (signedI p.pos j))
  ⟨e.lo/N, min limit (roundUp e.hi N)⟩

/-- Mixed products retain scale N². Terminal products are rounded to scale N
before the signed subtraction. All integer calculations use unbounded Int. -/
def crossI (divisor : Int) (v z : Ray) : ZI :=
  let times := fun i j : ZI => ZI.mk (i.lo*j.lo/divisor) (roundUp (i.hi*j.hi) divisor)
  minusI (signedI z.pos (times v.x z.y)) (signedI v.pos (times v.y z.x))

/-- (E.19). extra=N on the fine mixed grid and 1 on the later grid. -/
def tightenI (extra : Int) (v z : Ray) (a b : ZI) (r g : Int) (det : ZI) : ZI :=
  let cap := (absI det).hi
  let cap := if 0 < a.lo then min cap (roundUp (extra*(v.y.hi*g+z.y.hi*r)) a.lo) else cap
  let cap := if 0 < b.lo then min cap (roundUp (extra*(v.x.hi*g+z.x.hi*r)) b.lo) else cap
  ⟨max det.lo (-cap), min det.hi cap⟩

/-- Upper support from the box and each available coordinate elimination of a central slab. -/
def slabBound (N extra : Int) (v z : Ray) (det m A B : Int) : Int :=
  let boxMax := roundUp (A*v.x.hi+B*v.y.hi) N
  let c := if 0 < z.x.lo then min boxMax
    (roundUp (m*v.x.hi*extra+B*det) (extra*z.x.lo)) else boxMax
  if 0 < z.y.lo then min c (roundUp (m*v.y.hi*extra+A*det) (extra*z.y.lo)) else c

-- part MeasuredI
/-- One coordinate candidate for (E.1). When a denominator can vanish,
omit the upper cut and use a sign or box lower bound. In the terminal case
a denominator identically zero contributes no cut in either direction. -/
def axisCut (fine : Bool) (extra base : Int) (best x den c : ZI) (e other : Int) (det : ZI) : ZI :=
  let l := c.lo+e
  let h := c.hi+e
  let p := l*(if 0 ≤ l then x.lo else x.hi)*extra + other*det.lo
  let q := h*(if 0 ≤ h then x.hi else x.lo)*extra + other*det.hi
  if 0 < den.lo then
    ⟨min best.lo (p / (extra * if 0 ≤ p then den.hi else den.lo)),
     min best.hi (roundUp q (extra * if 0 ≤ q then den.lo else den.hi))⟩
  else if fine ∨ 0 < den.hi then ⟨min best.lo (if p < 0 then base else 0), best.hi⟩
  else best

/-- Two-sided enclosure of the signed support in (E.1) using both coordinate cuts. -/
def measuredI (fine : Bool) (N : Int) (v z : Ray) (det c : ZI) (A B e : Int) : ZI :=
  let unit := if fine then N else 1
  let init : ZI := ⟨(A*v.x.lo+B*v.y.lo)/N, roundUp (A*v.x.hi+B*v.y.hi) N⟩
  let base := if fine then -init.hi else -50*N
  let u := axisCut fine unit base init v.x z.x c e B det
  let t := axisCut fine unit base u v.y z.y (signedI (v.pos == z.pos) c) e A det
  ⟨max base t.lo, if fine then t.hi else max base t.hi⟩

/-- Bounds from the two signs of a single slab, ordered as R,S,B₁′,B₀
and the unrounded sum of the two upper numerators for the paired support. -/
structure BoundsI where
  r : Int
  s : Int
  half : Int
  bias : Int
  pairSum : Int


/-- Evaluate both slab orientations for the unpaired rows and the surviving pair. -/
def fromSlabI (fine : Bool) (N : Int) (v z : Ray) (det : ZI) (c d : ZI) (a b g : Int) : BoundsI :=
  let f := measuredI fine N v z det
  let pos := f c N N N
  let neg := f (negI c) N N N
  let u := (f c (N-a) (N-b) (N-g)).hi
  let l := (f (negI c) (N-a) (N-b) (N-g)).hi
  ⟨roundUp (pos.hi+neg.hi) 2,
   roundUp ((f d N N N).hi + (f (negI d) N N N).hi) 2,
   roundUp (max (u+neg.hi) (l+pos.hi)) 2,
   max (u + roundUp (neg.hi-pos.lo) 2) (l + roundUp (pos.hi-neg.lo) 2), u+l⟩

def tScale : Int := 1048576

/-- Eight sign triples per domain, X changing fastest. Domain numbers start at zero. -/
def termRoot (i : Fin 32) : Cell 9 :=
  let N := tScale
  let d := i.val / 8
  let z := unitI (if d = 0 then N else if d = 2 then roundUp (12*N) 5 else 2*N)
  let q : ZI := if d = 3 then ⟨N/4,N/2⟩ else ⟨N/2,3*N/4⟩
  let v := unitI (N+2*z.hi)
  let x := unitI (2*v.hi+q.hi)
  nine z z v v x x (unitI N) (unitI N) q

/-- Apply (E.14) only when the denominator sign and multiplier allow elimination. -/
def directedI (f : Int) (num den : ZI) (det cap low : Int) (pos : Bool) : Int :=
  let j := signedI (decide (0 ≤ den.hi)) den
  let m := signedI (!pos) (signedI (decide (0 ≤ den.hi)) num)
  if j.lo ≤ 0 ∨ m.lo < 0 then f else
    let s := det*cap - low*(if 0 ≤ low then m.lo else m.hi)
    max (-50*tScale) (min f (roundUp s (if 0 ≤ s then j.lo else j.hi)))

/-- Sequentially apply the two coordinate triples of (E.14). -/
def axesI (f : Int) (x v : Ray) (det A B low : Int) (pos : Bool) : Int :=
  let g := directedI f x.x v.x det B low pos
  directedI g (signedI (x.pos == v.pos) x.y) v.y det A low pos

/-- (E.15). The first directed term alone may use the fixed center p. -/
def olderI (x z : Ray) (det w g A B start : Int) (paired : Bool) : Int :=
  let u := x.x.hi + x.y.hi
  let p := if paired then roundUp (A*x.x.hi+B*x.y.hi) tScale else u
  let l := w-tScale+g
  let sum := fun s => axesI p x z det A B (l + if paired then g/2 else 0) s +
    axesI u x z det tScale tScale l (!s)
  min start (if paired then max (sum true) (sum false) else sum true)

/-- Truncate both magnitude intervals at the same upper bound. -/
def limitRay (v : Ray) (m : Int) : Ray := ⟨capI v.x m, capI v.y m, v.pos⟩

/-- Initial domain restrictions on Z, V and q. The third domain excludes zero Z. -/
def termStart (mode : Nat) (z v : Ray) (q : ZI) : Option (Ray × Ray × ZI) := do
  let N := tScale
  if mode = 2 then
    let lo := max z.x.lo z.y.lo
    let hi := max z.x.hi z.y.hi
    guard (0 < hi)
    let q := if 0 < lo then raiseI q (2*N-roundUp (3*N*N) lo) else q
    let q := raiseI q (N*N/hi)
    guard (ordered q)
    let z := minNormI (limitRay z (roundUp (3*N*N) (2*N-q.hi))) (N*N/q.hi)
    let v := minNormI v N
    guard (rayOK z && rayOK v)
    return (z,v,q)
  else
    let bound := if mode = 1 then 2*N else 2*N+2*N*N/q.hi
    let z := if mode = 1 then minNormI (limitRay z (roundUp (N*N) q.lo)) N else z
    guard (rayOK z && decide (bound ≤ v.x.hi + v.y.hi))
    let lo := max z.x.lo z.y.lo
    let q := if mode = 1 then
        (if 0 < lo then capI q (roundUp (N*N) lo) else q)
      else raiseI q (2*N*N/(v.x.hi+v.y.hi-2*N))
    let v := minNormI (minSumI v bound) (N+q.lo/2)
    let q := capI q (2*(max v.x.hi v.y.hi-N))
    guard (rayOK v && ordered q)
    return (z,v,q)

/-- Close on impossible bounds or the rounded sufficient inequality for (E.7). -/
def termPass (a b : ZI) (q s F G : Int) : Bool :=
  let N := tScale
  decide (2*F < s ∨ G < 0 ∨ a.hi*(2*F-3*s)+2*b.hi*G ≤
    2*(q*(2*N*N+(2*N-a.hi-b.hi)*q)/N))

/-- Tighten only against a strict violation. Do not recompute supports at this node. -/
def reverseCuts (z v x : Ray) (a b q : ZI) (s F G q2 h m : Int) : Option (Cell 9) := do
  let N := tScale
  let ρ := q.lo*q.lo/N
  let C := 2*(q.lo+ρ)*N
  let f := F+ρ-3*s/2
  let l := G+ρ
  let a := if 0 < f then raiseI a ((C-b.hi*l)/f) else a
  let b := raiseI b ((C-a.hi*max 0 f)/l)
  let top := if 0 < a.lo then min q2
    (roundUp (2*(a.hi*(F+ρ)+b.hi*l-C)) (3*a.lo)) else q2
  guard (0 ≤ top)
  let (x,a,b) ← contractI N x a b top
  let (v,a,b) ← contractI N v a b h
  let (z,a,b) ← contractI N z a b m
  return nine z.x z.y v.x v.y x.x x.y a b q

-- part TerminalPass
/-- §E.4 for (E.7). The lower bounds g,r,s are sampled at three distinct
points in the contraction. The interval vz is saved before truncating X. -/
def termContract (i : Fin 32) (c : Cell 9) : Option (Cell 9) := do
  let N := tScale
  let d := i.val / 8
  let (z,v,q) ← termStart d ⟨c 0,c 1,posBit i.val 2⟩ ⟨c 2,c 3,posBit i.val 1⟩ (c 8)
  let x := minNormI ⟨c 4,c 5,posBit i.val 0⟩ q.lo
  guard (rayOK x)
  let q2 := roundUp (q.hi*q.hi) N
  let (z,a,b) ← contractI N z (c 6) (c 7) N
  let (v,a,b) ← contractI N v a b q.hi
  let (x,a,b) ← contractI N x a b q2
  let A := N-a.lo/2
  let B := N-b.lo/2
  let g := (projectionI N a b z N).lo
  guard (g ≤ N)
  let top := N+z.x.hi+z.y.hi
  let bound := if d = 2 then N+roundUp (A*z.x.hi+B*z.y.hi) N-3*g/2
    else N+roundUp ((N-a.lo)*z.x.hi+(N-b.lo)*z.y.hi) N-g
  let v : Ray := ⟨capI v.x bound, capI v.y top,v.pos⟩
  guard (rayOK v)
  let m := min N (roundUp (top-v.x.lo) 2)
  let n₂ := min N (roundUp (top-v.y.lo) 2)
  let r := (projectionI N a b v q.hi).lo
  guard (g ≤ m ∧ 0 ≤ n₂ ∧ r ≤ q.hi)
  let vz := tightenI 1 v z a b q.hi m (crossI N v z)
  guard (ordered vz)
  let det := absI vz
  let mr := m-g/2
  let R := slabBound N 1 v z det.hi m N N
  let L := slabBound N 1 v z det.hi n₂ N N
  let P₀ := slabBound N 1 v z det.hi mr A B
  let one := fromSlabI false N v z det v.x v.y a.lo b.lo g
  guard (d = 2 ∨ 0 ≤ one.pairSum)
  let R := if d = 2 then olderI v z det.hi v.x.lo g N N R false else min R one.r
  let L := if d = 2 then olderI v z det.hi v.y.lo 0 N N L false else min L one.s
  let P₁ := if d = 2 then olderI v z det.hi v.x.lo g A B P₀ true else min P₀ one.half
  let xx := if d = 2 then x.x else capI x.x (q.hi-r+one.bias)
  let x : Ray := ⟨capI xx (min (P₁+q.hi-3*r/2) (R+q.hi-2*r)),capI x.y (L+q.hi),x.pos⟩
  guard (rayOK x)
  let h := min q.hi (roundUp (R+q.hi-x.x.lo) 2)
  let j := min q.hi (roundUp (L+q.hi-x.y.lo) 2)
  let s := (projectionI N a b x q2).lo
  guard (r ≤ h ∧ 0 ≤ j ∧ s ≤ q2)
  let xz := tightenI 1 x z a b q2 m (crossI N x z)
  let xv := tightenI 1 x v a b q2 h (crossI N x v)
  guard (ordered xz && ordered xv)
  let e := absI xz
  let y := (absI xv).hi
  let hr := h-r/2
  let p := slabBound N 1 x z e.hi mr A B
  let u := slabBound N 1 x z e.hi m N N
  let l := slabBound N 1 x z e.hi n₂ N N
  let F := min p (slabBound N 1 x v y hr A B)
  let G := min l (slabBound N 1 x v y j N N)
  let ok := termPass a b q.lo s
  guard (!ok F G)
  let two := fromSlabI false N x z e v.x v.y a.lo b.lo g
  let p := if d = 2 then olderI x z e.hi v.x.lo g A B p true else min p two.half
  let u := if d = 2 then olderI x z e.hi v.x.lo g N N u false else min u two.r
  let l := if d = 2 then olderI x z e.hi v.y.lo 0 N N l false else min l two.s
  let both := fun f h₀ m₀ => if 0 < det.lo then min f
    (roundUp (e.hi*h₀+y*m₀) det.lo) else f
  let F := both (min F p) hr mr
  let G := both (min G l) j n₂
  guard (!ok F G)
  let line := fun f cap c₁ c₂ low pos =>
    directedI (axesI f x v y c₁ c₂ low pos) xz vz y cap low pos
  let second := line l n₂ N N (x.y.lo-q.hi)
  let G := min G (second true + second false)
  guard (!ok F G)
  let first := fun pos => line p mr A B (x.x.lo-q.hi+3*r/2) pos +
    line u m N N (x.x.lo-q.hi+r) (!pos)
  let F := min F (max (first true) (first false))
  guard (!ok F G)
  reverseCuts z v x a b q s F G q2 h m

def face (i : Fin 32) (c : Cell 9) : Bool :=
  let hi := max (c 0).hi (c 1).hi
  let lo := max (c 0).lo (c 1).lo
  let q := c 8
  let N := tScale
  if i.val ≥ 16 then
    decide ((2*N-q.lo+1)*hi ≥ 3*N*N ∨ max 0 (q.lo-1)*lo ≤ N*N)
  else
    decide ((q.hi+1)*hi ≥ N*N ∨ 2*(max (c 2).lo (c 3).lo-N) ≤ q.hi+1)

def possible (pos : Bool) (x y a b : ZI) (v : Int) : Bool :=
  let d := if pos then -(max 0 b.lo) else b.hi
  let take := fun u : ZI => fun k : Int => (if 0 ≤ k then u.hi else u.lo)*k
  let N := tScale
  decide (N*N < x.hi*a.hi + take y d + 5*N ∨
    N*N < take x (2*a.hi-N) + take y (2*d-N) + N*v + 11*N)

def pressure (i : Fin 32) (c : Cell 9) : Bool := Id.run do
  let x := c 0
  let y := c 1
  let v := c 2
  let w := c 3
  let a := c 6
  let b := c 7
  let q := c 8
  let N := tScale
  let pos := posBit i.val 2
  if pos then
    let z := if i.val ≥ 16 then roundUp (3*N*N) (2*N-q.lo+1) else roundUp (N*N) (q.hi+1)
    if (decide (z ≤ y.hi) && possible pos x (raiseI y z) a b v.hi) ||
       (decide (z ≤ x.hi) && possible pos y (raiseI x z) b a v.hi) then return true
  let (x,y,v,w) := if i.val ≥ 16 then
      let cut := N*N / max 1 (q.lo-1)
      (capI x cut,capI y cut,v,w)
    else
      let cut := N+(q.hi+1)/2
      (x,y,capI v cut,capI w cut)
  return ordered x && ordered y && ordered v && ordered w &&
    (possible pos x y a b v.hi || possible pos y x b a v.hi)

def pack (cs : Array (Cell 9)) (k : Fin 9) (off n : Nat) : Nat :=
  if _ : n = 0 then 0
  else if _ : n = 1 then
    let u := cs[off]! k
    u.lo.toNat + (u.hi.toNat <<< 24)
  else
    let m := n/2
    pack cs k off m + (pack cs k (off+m) (n-m) <<< (64*m))
termination_by n
decreasing_by all_goals omega

def literal (cs : Array (Cell 9)) (off n : Nat) : Expr := Id.run do
  let mut v := mkApp (mkConst `Matrix.vecEmpty [.zero]) (mkConst ``Nat)
  for j in [0:9] do
    let k : Fin 9 := Fin.ofNat 9 (8-j)
    v := mkApp4 (mkConst `Matrix.vecCons [.zero]) (mkConst ``Nat) (mkNatLit j)
      (mkRawNatLit (pack cs k off n)) v
  return mkApp2 (mkConst `StatePeaks.Proof.Mesh.Lanes.Block.mk) (mkNatLit n) v

/-- Recover the nine columns of a previously generated literal. -/
def columns (v : Expr) : Option (Nat × Array Nat) := do
  let n ← (v.getArg! 0).getArg! 1 |>.rawNatLit?
  let mut tail := v.appArg!
  let mut ws := #[]
  for _ in [0:9] do
    ws := ws.push (← (tail.getArg! 2).rawNatLit?)
    tail := tail.appArg!
  return (n,ws)

def children (i : Fin 32) (onFace : Bool) (n : Nat) (ws : Array Nat) :
    Array (Cell 9) := Id.run do
  let keep := if onFace then face i else pressure i
  let mut left := #[]
  let mut right := #[]
  for j in [0:n] do
    let bands := ws.map fun w =>
      let t := (w >>> (64*j)).toUInt64
      ZI.mk (Int.ofNat (t &&& 0xffffff).toNat) (Int.ofNat ((t >>> 24) &&& 0xffffff).toNat)
    let c : Cell 9 := fun k => bands[k.val]!
    if let some (l,r) := halves c then
      if let some z := termContract i l then
        if keep z then left := left.push z
      if let some z := termContract i r then
        if keep z then right := right.push z
  return left ++ right

/-- Adjacent slices often use the same source batch. Only a literal with
identical contents, root and boundary rule can reuse these proposed cells. -/
structure Recent where
  root : Fin 32
  onFace : Bool
  input : Expr
  output : Array (Cell 9)

initialize recent : IO.Ref (List Recent) ← IO.mkRef []

def propose (i : Fin 32) (onFace : Bool) (p : Ident) : TermElabM (Array (Cell 9)) := do
  let name ← realizeGlobalConstNoOverloadWithInfo p
  let .defnInfo d ← getConstInfo name | throwErrorAt p "expected a data definition"
  let prev ← recent.get
  if let some hit := prev.find? (fun r => r.root == i && r.onFace == onFace && r.input == d.value) then
    return hit.output
  let some (n,ws) := columns d.value | throwErrorAt p "expected a block of natural literals"
  let cs := children i onFace n ws
  recent.set (⟨i,onFace,d.value,cs⟩ :: prev.take 2)
  return cs

elab "contractedRoot " r:num : term => do
  unless r.getNat < 32 do throwErrorAt r "invalid root"
  let i := Fin.ofNat 32 r.getNat
  let some c := termContract i (termRoot i) | throwErrorAt r "root already closed"
  return literal #[c] 0 1

elab "childBatch " r:num f:num start:num size:num "[" ps:ident,* "]" : term => do
  unless r.getNat < 32 do throwErrorAt r "invalid root"
  let i := Fin.ofNat 32 r.getNat
  let mut cs := #[]
  for p in ps.getElems do cs := cs ++ (← propose i (f.getNat == 1) p)
  if start.getNat + size.getNat > cs.size then
    throwError "insufficient successors ({cs.size}) for this slice"
  return literal cs start.getNat size.getNat
