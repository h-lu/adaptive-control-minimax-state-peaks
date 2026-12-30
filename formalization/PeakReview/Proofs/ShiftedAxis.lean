module

public import PeakReview.Proofs.ShiftedCut

/-! Each measured support uses two signed numerators, with denominator selection by their signs and the prescribed zero-endpoint fallback. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def Parts.floor (p : Parts) (k N : ℕ) (d : Band) :=
  floorK k p.p p.n (N *ₙ (bif Nat.ble p.n p.p then d.h else d.l))
def Parts.ceil (p : Parts) (k N : ℕ) (d : Band) :=
  ceilK k p.p p.n (N *ₙ (bif Nat.ble p.n p.p then d.l else d.h))

variable (p q : Parts) (k N : ℕ) (d : Band)

theorem lo_val (hN : 0 < N) (hd : d.good) (hl : 0 < d.l) :
    (p.floor k N d : ℤ) = shift k (p.val / (N * if 0 ≤ p.val then d.val.hi else d.val.lo)) := by
  have hh := hl.trans_le ((good_iff d).mp hd)
  have hc : (Nat.ble p.n p.p = true) ↔ 0 ≤ p.val := by simp [Parts.val]
  rw [Parts.floor,floorK_eq _ _ _ (by rw [Nat.mul_eq,Bool.cond_eq_ite]; split <;> positivity),
    Nat.mul_eq,Int.natCast_mul,Bool.cond_eq_ite]
  simp only [hc]
  split_ifs <;> rfl

theorem hi_val (hN : 0 < N) (hd : d.good) (hl : 0 < d.l) :
    (q.ceil k N d : ℤ) = shift k (roundUp q.val (N * if 0 ≤ q.val then d.val.lo else d.val.hi)) := by
  have hh := hl.trans_le ((good_iff d).mp hd)
  have hc : (Nat.ble q.n q.p = true) ↔ 0 ≤ q.val := by simp [Parts.val]
  rw [Parts.ceil,ceilK_eq _ _ _ (by rw [Nat.mul_eq,Bool.cond_eq_ite]; split <;> positivity),
    Nat.mul_eq,Int.natCast_mul,Bool.cond_eq_ite]
  simp only [hc]
  split_ifs <;> rfl

def refineAxis (k N base : ℕ) (best d : Band) (p q : Parts) : Band :=
  bif Nat.beq d.l 0 then
    ⟨small best.l (bif Nat.blt p.p p.n then base else k),best.h⟩
  else ⟨small best.l (p.floor k N d),small best.h (q.ceil k N d)⟩

theorem refine_val (hN : 0 < N) (hd : d.good) (base : ℤ) (best : ZI) (b : ℕ)
    (t : Band) (hb : shift k base = b) (ht : translated k best = t.val) :
    translated k
      (if 0 < d.val.lo then
        ⟨min best.lo (p.val / (N * if 0 ≤ p.val then d.val.hi else d.val.lo)),
         min best.hi (roundUp q.val (N * if 0 ≤ q.val then d.val.lo else d.val.hi))⟩
       else ⟨min best.lo (if p.val < 0 then base else 0), best.hi⟩) =
    (refineAxis k N b t d p q).val := by
  obtain ⟨he,hf⟩ := ZI.mk.inj ht
  by_cases hl : d.l = 0
  · have h0 : ¬0 < d.val.lo := by simp [Band.val,hl]
    have hs : Nat.blt p.p p.n = true ↔ p.val < 0 := by simp [Parts.val]
    rw [ite_eq_right h0,refineAxis,show Nat.beq d.l 0 = true by simp [hl],Bool.cond_true]
    simp only [translated,shift_min,he,hf,Band.val,small_nat,Nat.cast_min,
      Bool.cond_eq_ite,hs]
    split <;> simp only [hb,shift_zero]
  have hl' := Nat.pos_of_ne_zero hl
  rw [ite_eq_left (show 0 < d.val.lo by simp [Band.val,hl']),refineAxis,
    show Nat.beq d.l 0 = false by rw [Bool.eq_false_iff,ne_eq,Nat.beq_eq]; exact hl,Bool.cond_false]
  simp only [translated,shift_min,he,hf,Band.val,small_nat,Nat.cast_min,
    lo_val _ _ _ _ hN hd hl',hi_val _ _ _ _ hN hd hl']

