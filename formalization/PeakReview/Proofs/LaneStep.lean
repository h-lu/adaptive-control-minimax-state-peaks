module

public import PeakReview.Proofs.LaneStart

/-! An entire terminal transition in parallel. Each open lane returns exactly the frozen contracted cell. -/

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


def run (d : ℕ) (z v x : Pair n) (a b q : Band n) : Output n :=
  let c := start d z v q
  (project d c.z.clean c.v.clean x a b c.q.clean).require c.ok

theorem run_open {d : ℕ} (hd : d=1 ∨ d=2) {z v x : Pair n} {a b q : Band n}
    (he : E7.run d (z.get j) (v.get j) (x.get j) (a.get j) (b.get j) (q.get j) = some t) :
    (run d z v x a b q).Read j t := by
  obtain ⟨⟨Z,V,Q⟩,hs,he⟩ := Option.bind_eq_some_iff.mp he
  have e := start_open hd hs
  let c := start d z v q
  have order : rayOK (c.z.get j) ∧ rayOK (c.v.get j) ∧ ordered (c.q.get j) := by
    have h := e.ok
    rcases hd with rfl | rfl
    · simp only [start,show ¬(1:ℕ)=2 by decide,ite_false,startOne,Test.val_both,Bool.and_eq_true,
        pair_val,order_val] at h
      exact ⟨h.1.1.1,h.1.2,h.2⟩
    simp only [start,ite_true,startTwo,Test.val_both,Bool.and_eq_true,pair_val,order_val] at h
    exact ⟨h.1.2,h.2,h.1.1.2⟩
  apply Output.Read.guard _ e.ok
  apply project_open
  rw [Pair.keep order.1,Pair.keep order.2.1,Band.keep _ order.2.2,e.left,e.right,e.param]
  exact he

def step (i : Fin 32) (c : Nine n) : Output n :=
  run (i.val/8) ⟨c 0,c 1,posBit i.val 2⟩ ⟨c 2,c 3,posBit i.val 1⟩
    ⟨c 4,c 5,posBit i.val 0⟩ (c 6) (c 7) (c 8)

theorem step_open (hi : i.val/8=1 ∨ i.val/8=2) {s : Nine n}
    (he : termContract i (read9 s j) = some t) : (step i s).Read j t := by
  rw [E7.agree] at he
  apply run_open hi
  exact he

