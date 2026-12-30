module

public import PeakReview.Proofs.LaneExit

/-! Propagating all three reverse cuts. Only the case returning a cell is needed. -/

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


abbrev Nine (n : ℕ) := Fin 9 → Band n

def read9 (s : Nine n) (j : ℕ) : Cell 9 := fun k => (s k).get j

def record9 (p v x : Pair n) (a b q : Band n) : Nine n :=
  ![p.x,p.y,v.x,v.y,x.x,x.y,a,b,q]

@[simp] theorem record9_read (p v x : Pair n) (a b q : Band n) :
    read9 (record9 p v x a b q) j =
      cell9 (p.get j) (v.get j) (x.get j) (a.get j) (b.get j) (q.get j) := by
  funext k; fin_cases k <;> rfl

structure Output (n : ℕ) where
  cells : Nine n
  ok : Test n

def Output.require (o : Output n) (g : Test n) : Output n := ⟨o.cells,g ∧ᵥ o.ok⟩

structure Output.Read (o : Output n) (j : ℕ) (t : Cell 9) : Prop where
  ok : o.ok.val j
  cells : read9 o.cells j = t

theorem Output.Read.guard {o : Output n} {g : Test n} (h : o.Read j t) (e : g.val j) :
    (o.require g).Read j t := ⟨Bool.and_eq_true_iff.mpr ⟨e,h.ok⟩,h.cells⟩

def triple (z v x : Pair n) (a b q : Band n) (u h m : Number n) : Output n :=
  let e := contract x a b u
  let f := contract v e.a e.b h
  let g := contract z f.a f.b m
  ⟨record9 g.p f.p e.p g.a g.b q,e.ok ∧ᵥ f.ok ∧ᵥ g.ok⟩

def exactTriple (z v x : Ray) (a b q : ZI) (u h m : ℤ) : Option (Cell 9) := do
  let (x,a,b) ← contractI tScale x a b u
  let (v,a,b) ← contractI tScale v a b h
  let (z,a,b) ← contractI tScale z a b m
  return cell9 z v x a b q

theorem triple_open {z v x : Pair n} {a b q : Band n} {u h m : Number n}
    (he : exactTriple (z.get j) (v.get j) (x.get j) (a.get j) (b.get j) (q.get j)
        (u.val j) (h.val j) (m.val j) = some t) :
    (triple z v x a b q u h m).Read j t := by
  dsimp only [exactTriple] at he
  obtain ⟨⟨X,A,B⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨V,C,D⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨Z,E,H⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  rw [Option.pure_def,Option.some.injEq] at he
  have ex := contract_open hx
  rw [←ex.fst,←ex.snd] at hv
  have ev := contract_open hv
  rw [←ev.fst,←ev.snd] at hz
  have ez := contract_open hz
  dsimp only [triple]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ex.ok,ev.ok⟩,ez.ok⟩,?_⟩
  rw [record9_read,ez.pair,ev.pair,ex.pair,ez.fst,ez.snd,he]

theorem inputs_ordered {z v x : Ray} {a b q : ZI} {u h m : ℤ}
    (he : exactTriple z v x a b q u h m = some t) :
    ordered a ∧ ordered b := by
  obtain ⟨⟨_,A,B⟩,hx,_⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,ha,hb,_,ea,eb⟩ := Depth.subContract hx
  simp only [ordered,decide_eq_true_eq] at ea eb ⊢
  exact ⟨ha.1.trans (ea.trans ha.2),hb.1.trans (eb.trans hb.2)⟩

def reverse (z v x : Pair n) (a b q : Band n) (s F G q2 h m : Number n) : Output n :=
  let c := caps a b q s F G
  let u := capTop c.1.clean c.2.clean q F G q2
  (triple z v x c.1.clean c.2.clean q (max 0 u) h m).require
    (c.1.order ∧ᵥ c.2.order ∧ᵥ (0 ≤ᵥ u))

theorem reverse_open {z v x : Pair n} {a b q : Band n} {s F G q2 h m : Number n}
    (he : reverseCuts (z.get j) (v.get j) (x.get j) (a.get j) (b.get j) (q.get j)
        (s.val j) (F.val j) (G.val j) (q2.val j) (h.val j) (m.val j) = some t) :
    (reverse z v x a b q s F G q2 h m).Read j t := by
  let c := caps a b q s F G
  let u := capTop c.1.clean c.2.clean q F G q2
  let R := exactCaps (a.get j) (b.get j) (q.get j) (s.val j) (F.val j) (G.val j)
  let S := exactTop R.1 R.2 (q.get j) (F.val j) (G.val j) (q2.val j)
  change (do
    guard (0 ≤ S)
    exactTriple (z.get j) (v.get j) (x.get j) R.1 R.2 (q.get j) S (h.val j) (m.val j)) = _ at he
  obtain ⟨hs,he⟩ := Depth.keepGuard.mp he
  have eq : (c.1.get j,c.2.get j) = R := caps_val .. 
  have ea := congrArg Prod.fst eq
  have eb := congrArg Prod.snd eq
  change c.1.get j = R.1 at ea
  change c.2.get j = R.2 at eb
  obtain ⟨oa,ob⟩ := inputs_ordered he
  rw [←ea] at oa
  rw [←eb] at ob
  have wa := (c.1.keep oa).trans ea
  have wb := (c.2.keep ob).trans eb
  have eu : u.val j = S := by unfold u; rw [capTop_val,wa,wb]
  apply Output.Read.guard
  · apply triple_open
    rw [wa,wb,Number.val_max,val_0,eu,max_eq_right hs]
    exact he
  simp only [Test.val_both,Bool.and_eq_true,order_val,Number.val_le,val_0]
  exact ⟨⟨oa,ob⟩,decide_eq_true (eu.symm ▸ hs)⟩

