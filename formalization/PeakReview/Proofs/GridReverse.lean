module

public import PeakReview.Proofs.GridStart

/-! Reverse cuts lower the two magnitudes only on the strict-violation branch, then project in the order X, V, Z. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def reverseCuts (z v x : Beam) (a b q : Bar) (s F G q2 h m : Z) : Option (Frame 9) := do
  let N := tScale
  let ρ := q.lo ⊠ q.lo ⊘ N
  let C := 2 ⊠ (q.lo ⊞ ρ) ⊠ N
  let f := F ⊞ ρ ⊟ 3 ⊠ s ⊘ 2
  let l := G ⊞ ρ
  let a := if 0 ≺ f then raiseI a ((C ⊟ b.hi ⊠ l) ⊘ f) else a
  let b := raiseI b ((C ⊟ a.hi ⊠ Z.high 0 f) ⊘ l)
  let top := if 0 ≺ a.lo then Z.low q2
    (roundUp (2 ⊠ (a.hi ⊠ (F ⊞ ρ) ⊞ b.hi ⊠ l ⊟ C)) (3 ⊠ a.lo)) else q2
  guard (0 ≼ top)
  let (x,a,b) ← contractI N x a b top
  let (v,a,b) ← contractI N v a b h
  let (z,a,b) ← contractI N z a b m
  return ![z.x,z.y,v.x,v.y,x.x,x.y,a,b,q]


theorem branch {u v : Prop} [Decidable u] [Decidable v] {x : Option (Frame n)}
    {y : Option (Cell n)} (h : u ↔ v) (hs : x.map cell = y) :
    (do guard u; x).map cell = (do guard v; y) := by
  rw [gate,gate,map_choice,hs,Option.map_none]
  by_cases hu : u
  · rw [ite_eq_left hu,ite_eq_left (h.mp hu)]
  rw [ite_eq_right hu,ite_eq_right (mt h.mpr hu)]

theorem bind_step {α β : Type} {v : α → β} {p : Option α} {q : Option β}
    {f : α → Option (Frame n)} {g : β → Option (Cell n)}
    (he : p.map v = q) (h : ∀ t, (f t).map cell = g (v t)) :
    (p >>= f).map cell = (q >>= g) := by
  subst q
  cases p with
  | none => rfl
  | some a => exact h a

theorem take_step {N r : Z} {p : Beam} {a b : Bar}
    {N' r' : ℤ} {p' : Ray} {a' b' : ZI}
    {f : Beam × Bar × Bar → Option (Frame n)}
    {g : Ray × ZI × ZI → Option (Cell n)}
    (hn : N.val = N') (hp : p.val = p') (ha : a.val = a') (hb : b.val = b')
    (hr : r.val = r')
    (h : ∀ x y z, (f (x,y,z)).map cell = g (x.val,y.val,z.val)) :
    (contractI N p a b r >>= f).map cell = (StatePeaks.contractI N' p' a' b' r' >>= g) := by
  subst N' p' a' b' r'
  apply bind_step (contract_val ..)
  rintro ⟨x,y,z⟩
  exact h x y z

variable (z v x : Beam) (a b q : Bar) (s F G q2 h m : Z)

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem reverse_val : (reverseCuts z v x a b q s F G q2 h m).map cell =
    StatePeaks.reverseCuts z.val v.val x.val a.val b.val q.val
      s.val F.val G.val q2.val h.val m.val := by
  dsimp only [reverseCuts,StatePeaks.reverseCuts]
  apply branch
  · simp
  apply take_step
  all_goals try solve | rfl | simp
  intro x' a' b'
  apply take_step
  all_goals try solve | rfl | simp
  intro v' a'' b''
  apply take_step
  all_goals try solve | rfl | simp
  intro z' a''' b'''
  simp only [Option.pure_def,Option.map_some,Option.some.injEq]
  funext i
  fin_cases i <;> rfl

