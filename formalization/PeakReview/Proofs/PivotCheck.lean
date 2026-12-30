module

public import PeakReview.Proofs.OrderClip
public import PeakReview.Proofs.QuarticCode

/-! Check roots and corner signs with an exact sufficient condition for the original pivot node. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

namespace Pack

variable {B : ℕ} {w : Expn n} {l : List (TermZ n)} {k : ℕ}

namespace Quartic

variable {c : PivotCase} {ep : EndCase} {s : Simplex 4} {j : Fin 64}

def trial (c : PivotCase) (ep : EndCase) (j : Fin 64) (s : Simplex 4) :
    Decision (Simplex 4) :=
  if !fits s then .fail
  else if signs 39 101 (formula c ep (coefficients s) j) then .close
  else
    let (i,k) := longest s
    let (l,r) := splitEdge s i k
    if i = k then .fail else .branch l r

theorem node (he : ep.sig.natAbs ≤ 1) (c : PivotCase) (j : Fin 64) (s : Simplex 4) :
    trial c ep j s = .fail ∨ pivotNode c ep j s = .close ∨
      pivotNode c ep j s = trial c ep j s := by
  by_cases hs : fits s = true
  · obtain ⟨hp,hr⟩ := bounded hs he c j
    have hf := hp.fourth hr
    by_cases h : (pivotForm c ep (inputs s) j).nonneg = true
    · exact .inr (.inl (by simp only [pivotNode,hf,h,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false]))
    have hn := mt (sign_check hp hr) h
    rw [reads] at hn
    right; right
    simp only [trial,pivotNode,hf,hs,h,hn,Bool.not_true,Bool.false_eq_true,ite_false]
  exact .inl (by simp [trial,hs])

theorem transfer {α : Type} {a b : α → Decision α}
    (h : ∀ s, a s = .fail ∨ b s = .close ∨ b s = a s) {s : α} {k : ℕ}
    (ht : verifyTree a k s = true) : verifyTree b k s = true := by
  induction k generalizing s with
  | zero =>
    rw [verifyTree] at ht ⊢
    rcases h s with h'|h'|h'
    · rw [h'] at ht; contradiction
    · rw [h']
    rwa [h']
  | succ k ih =>
    rw [verifyTree] at ht ⊢
    rcases h s with h'|h'|h'
    · rw [h'] at ht; contradiction
    · rw [h']
    rw [h']
    cases ha : a s with
    | close => rfl
    | fail => rw [ha] at ht; contradiction
    | branch l r =>
      rw [ha] at ht
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
      exact Bool.and_eq_true_iff.mpr ⟨ih hl,ih hr⟩

open Poly.Lattice

def checked (c : PivotCase) (ep : EndCase) : Bool :=
  decide (ep.sig.natAbs ≤ 1) && (roots c ep).all fun s =>
    (List.finRange 64).all (fun j => verifyTree (trial c ep j) 4 s)

def row (c : PivotCase) := (endpoints c).all (checked c)

theorem of_rows (h : ∀ c, row c = true) : Claim.pivotTrees := by
  intro c ep he s hs j
  rw [roots_eq] at hs
  have hh : checked c ep = true := List.all_eq_true.mp (h c) ep he
  obtain ⟨hsg,hr⟩ := Bool.and_eq_true_iff.mp hh
  exact transfer (node (of_decide_eq_true hsg) c j)
    (List.all_eq_true.mp (List.all_eq_true.mp hr s hs) j (List.mem_finRange j))

