module

public import PeakReview.Proofs.MixedFork

/-! A proposed branch is valid if the open case forces that split and the two assigned children both pass. A closed cell requires a checked failed guard. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def source : Six :=
  let z := Band.mk 0 6000000
  let v := Band.mk 0 13000000
  let a := Band.mk 0 1000000
  ⟨⟨z,z⟩,⟨v,v⟩,a,a⟩


variable (i : Fin 12) (c : Six)

def succeeded (k : ℕ) :=
  i.val / 4 < 2 → c.sized → verifyTree (mixNode i) k c.val = true

def candidate (u s : Bool) (v : Six) := (v.reading u s).c.both

theorem source_eq (hd : i.val / 4 < 2) : source.val = mixRoot i := by
  unfold mixRoot
  rw [ite_eq_right hd.ne]
  rfl

theorem from_source (h : succeeded i source 120) (hd : i.val / 4 < 2) :
    verifyTree (mixNode i) 120 (mixRoot i) = true := by
  rw [← source_eq i hd]
  exact h hd ⟨le_rfl,le_rfl⟩

def checkHere := c.keep (i.val/4) (posBit i.val 1) (posBit i.val 0)

def splitHere := candidate (posBit i.val 1) (posBit i.val 0) c

theorem close {k : ℕ} (h : checkHere i c = false) : succeeded i c k := by
  intro hd hc
  have h0 : mixNode i c.val = .close := by
    rw [mixNode,initial_eq i hd]
    cases hy : beginRaw c _ _ _ with
    | none => rfl
    | some z =>
      have he := (keep_open hd hc hy).1
      exact (Bool.false_ne_true (h.symm.trans he)).elim
  cases k <;> rw [verifyTree,h0]

theorem fork {k : ℕ} (h : (splitHere i c).valid)
    (hl : succeeded i (splitHere i c).l k) (hr : succeeded i (splitHere i c).r k) :
    succeeded i c (k+1) := by
  intro hd hc
  rw [verifyTree,mixNode,initial_eq i hd]
  cases hy : beginRaw c _ _ _ with
  | none => rfl
  | some z =>
    obtain ⟨ho,rfl,hs⟩ := keep_open hd hc hy
    have hs' := both_val (sorted_of_keep ho) h
    unfold weights at hs'
    dsimp only
    rw [hs']
    obtain ⟨h₁,h₂⟩ := cut_size hs _ h
    exact Bool.and_eq_true_iff.mpr ⟨hl hd h₁,hr hd h₂⟩

