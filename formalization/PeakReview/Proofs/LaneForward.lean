module

public import PeakReview.Proofs.LaneFinish

/-! Projection cuts from the first ray onwards and the intervening width and support tests. -/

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


def vCut (d : ℕ) (z v : Pair n) (a b : Band n) (g : Number n) : Pair n :=
  let top := 1048576 + z.x.hi+z.y.hi
  let bound := if d=2 then
      1048576+((1048576-a.lo.half)*z.x.hi + (1048576-b.lo.half)*z.y.hi).up-(g.scale 3).half
    else 1048576+((1048576-a.lo)*z.x.hi+(1048576-b.lo)*z.y.hi).up-g
  ⟨v.x.cap bound,v.y.cap top,v.pos⟩

theorem vCut_val (d : ℕ) (z v : Pair n) (a b : Band n) (g : Number n) :
    (vCut d z v a b g).get j = E7.vCut d (z.get j) (v.get j) (a.get j) (b.get j) (g.val j) := by
  simp only [vCut,Pair.get,cap_val,Number.val_cond];rfl

def advance (d : ℕ) (z v x : Pair n) (a b q : Band n) : Output n :=
  let g := proj z a b
  let p := vCut d z v a b g
  let w : Stage n := ⟨⟨d,z,p.clean,a,b,g⟩,q,proj p.clean a b⟩
  (w.next x).require ((g ≤ᵥ 1048576) ∧ᵥ p.order)

theorem advance_open (d : ℕ) (z v x : Pair n) (a b q : Band n)
    (he : E7.advance d (z.get j) (v.get j) (x.get j) (a.get j) (b.get j) (q.get j) = some t) :
    (advance d z v x a b q).Read j t := by
  dsimp only [E7.advance,E7.projZ,E7.projV] at he
  obtain ⟨hg,he⟩ := Depth.keepGuard.mp he
  obtain ⟨hp,he⟩ := Depth.keepGuard.mp he
  rw [←proj_val] at hg hp he
  rw [←vCut_val] at hp he
  apply Output.Read.guard
  · apply Stage.next_open
    rw [Stage.get,Base.get,proj_val (vCut d z v a b (proj z a b)).clean a b (q.get j).hi,Pair.keep hp]
    exact he
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hg,hp⟩

def project (d : ℕ) (z v x : Pair n) (a b q : Band n) : Output n :=
  let u := x.norm q.lo
  let p := contract z a b 1048576
  let r := contract v p.a p.b q.hi
  let l := contract u.clean r.a r.b (q.hi*q.hi).up
  (advance d p.p r.p l.p l.a l.b q).require (u.order ∧ᵥ p.ok ∧ᵥ r.ok ∧ᵥ l.ok)

theorem project_open (d : ℕ) (z v x : Pair n) (a b q : Band n)
    (he : E7.project d (z.get j) (v.get j) (x.get j) (a.get j) (b.get j) (q.get j) = some t) :
    (project d z v x a b q).Read j t := by
  dsimp only [E7.project] at he
  obtain ⟨hu,he⟩ := Depth.keepGuard.mp he
  obtain ⟨⟨Z,A,B⟩,hz,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨V,C,D⟩,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨X,E,H⟩,hx,he⟩ := Option.bind_eq_some_iff.mp he
  rw [lo_get,←norm_val] at hu hx
  have ez := contract_open (r := (1048576 : Number n)) hz
  rw [←ez.fst,←ez.snd,hi_get] at hv
  have ev := contract_open hv
  rw [←ev.fst,←ev.snd,←Pair.keep hu] at hx
  have ex := contract_open (r := (q.hi*q.hi).up) hx
  apply Output.Read.guard
  · apply advance_open
    rw [ez.pair,ev.pair,ex.pair,ex.fst,ex.snd]
    exact he
  simp only [Test.val_both,Bool.and_eq_true,pair_val]
  exact ⟨⟨⟨hu,ez.ok⟩,ev.ok⟩,ex.ok⟩

