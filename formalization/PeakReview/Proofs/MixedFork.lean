module

public import PeakReview.Proofs.MixedPivot

/-! Split the chosen band at the integer midpoint and retain both closed faces. No width-zero or width-one split is permitted. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


structure Fork where
  valid : Bool
  l : Six
  r : Six

def cutAt (x : Band) (f : Band → Six) : Fork :=
  let m := (x.l +ₙ x.h) /ₙ 2
  ⟨Nat.blt (Nat.succ x.l) x.h, f ⟨x.l,m⟩, f ⟨m,x.h⟩⟩

def Six.fork (c : Six) (i : Fin 6) : Fork :=
  match i.val with
  | 0 => cutAt c.z.x fun b => ⟨⟨b,c.z.y⟩,c.v,c.a,c.b⟩
  | 1 => cutAt c.z.y fun b => ⟨⟨c.z.x,b⟩,c.v,c.a,c.b⟩
  | 2 => cutAt c.v.x fun b => ⟨c.z,⟨b,c.v.y⟩,c.a,c.b⟩
  | 3 => cutAt c.v.y fun b => ⟨c.z,⟨c.v.x,b⟩,c.a,c.b⟩
  | 4 => cutAt c.a fun b => ⟨c.z,c.v,b,c.b⟩
  | _ => cutAt c.b fun b => ⟨c.z,c.v,c.a,b⟩

def Six.both (c : Six) := c.fork c.argmax

def Splits (c : Six) (i : Fin 6) (g : Fork) :=
  let x := c.val i
  let m := (x.lo+x.hi)/2
  g.valid = true → (x.lo < m ∧ m < x.hi) ∧
    g.l.val = Function.update c.val i ⟨x.lo,m⟩ ∧
    g.r.val = Function.update c.val i ⟨m,x.hi⟩

theorem cuts {c : Six} {i : Fin 6} {x : Band} {f : Band → Six} (hx : c.val i = x.val)
    (hf : ∀ y, (f y).val = Function.update c.val i y.val) : Splits c i (cutAt x f) := by
  simp only [Splits,hx,cutAt,Nat.blt_eq,hf]
  intro h
  exact ⟨by dsimp only [Band.val]; omega,rfl,rfl⟩

theorem fork_correct (c : Six) (i : Fin 6) : Splits c i (c.fork i) := by
  fin_cases i <;> dsimp [Six.fork] <;> apply cuts rfl <;> intro y <;> funext j <;>
    fin_cases j <;> rfl

theorem both_val {c : Six} (hs : c.sorted) (h : c.both.valid) :
    bisectI weights c.val = .branch c.both.l.val c.both.r.val := by
  obtain ⟨hm,hl,hr⟩ := fork_correct c c.argmax h
  dsimp only [bisectI]
  rw [pivot_eq hs,ite_eq_left hm,← hl,← hr]
  rfl

theorem cut_size {c : Six} (h : c.sized) (i : Fin 6) (hv : (c.fork i).valid) :
    (c.fork i).l.sized ∧ (c.fork i).r.sized := by
  fin_cases i <;> simp [Six.fork,cutAt,Six.sized,show ∀ a b : ℕ, a /ₙ b = a / b from fun _ _ => rfl] at h hv ⊢ <;> omega

