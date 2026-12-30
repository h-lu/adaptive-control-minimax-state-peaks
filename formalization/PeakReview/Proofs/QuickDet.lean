module

public import PeakReview.Proofs.QuickProjection

/-! Tightening a signed determinant restricts its absolute upper endpoint and preserves the lower one whenever the result is ordered. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def cut (best v d : ℕ) :=
  bif Nat.beq d 0 then best else small best (up v d)

def projectDet (N : ℕ) (p t : Duo) (a b : Band) (r g : ℕ) (d : Band) : Band :=
  let k := cut d.h (N *ₙ (p.y.h *ₙ g +ₙ t.y.h *ₙ r)) a.l
  ⟨d.l,cut k (N *ₙ (p.x.h *ₙ g +ₙ t.x.h *ₙ r)) b.l⟩

def central (N : ℕ) (p t : Duo) (d m A B : ℕ) :=
  let box := up (A *ₙ p.x.h +ₙ B *ₙ p.y.h) N
  let k := cut box (m *ₙ p.x.h *ₙ N +ₙ B *ₙ d) (N *ₙ t.x.l)
  cut k (m *ₙ p.y.h *ₙ N +ₙ A *ₙ d) (N *ₙ t.y.l)

theorem cut_val (k n d : ℕ) :
    (cut k n d : ℤ) = if 0 < (d : ℤ) then min ↑k (roundUp n d) else ↑k := by
  by_cases hd : d = 0
  · simp [cut,hd]
  simp [cut,hd,Bool.cond_eq_ite,Nat.pos_of_ne_zero hd]

theorem cut_le (k n d : ℕ) : cut k n d ≤ k := by
  simp only [cut,Bool.cond_eq_ite,small_nat]
  split
  · exact le_rfl
  exact min_le_left _ _

variable (N : ℕ) (p t : Duo) (a b : Band) (s u : Bool) (r g : ℕ) (d : Band)

theorem squeeze (v : ZI) (k : ℕ) (hk : (k:ℤ) ≤ (absI v).hi)
    (h : ordered ⟨max v.lo (-(k:ℤ)),min v.hi k⟩) :
    (absI v).lo ≤ k ∧
    absI ⟨max v.lo (-(k:ℤ)),min v.hi k⟩ = ZI.mk (absI v).lo k := by
  simp only [ordered,decide_eq_true_eq,absI,ZI.mk.injEq] at h hk ⊢
  omega

theorem det_cap (v : ZI) (hv : absI v = d.val) :
    tightenI N (p.val s) (t.val u) a.val b.val r g v =
    let k : ℤ := (projectDet N p t a b r g d).h
    ⟨max v.lo (-k),min v.hi k⟩ := by
  simp only [tightenI,hv,Band.val,projectDet,cut_val,Nat.mul_eq,Nat.add_eq,
    Int.natCast_mul,Int.natCast_add,Duo.val]

theorem det_val {v : ZI} (hv : absI v = d.val)
    (h : ordered (tightenI N (p.val s) (t.val u) a.val b.val r g v)) :
    (projectDet N p t a b r g d).good ∧
    absI (tightenI N (p.val s) (t.val u) a.val b.val r g v) =
      (projectDet N p t a b r g d).val := by
  rw [det_cap N p t a b s u r g d v hv] at h ⊢
  have hk : ((projectDet N p t a b r g d).h : ℤ) ≤ (absI v).hi := by
    rw [hv]
    exact Int.ofNat_le.mpr ((cut_le ..).trans (cut_le ..))
  obtain ⟨h₁,h₂⟩ := squeeze v _ hk h
  rw [hv] at h₁ h₂
  exact ⟨(good_iff _).mpr (Int.ofNat_le.mp h₁),h₂⟩

theorem central_val (hN : 0 < N) (D m A B : ℕ) :
    slabBound N N (p.val s) (t.val u) D m A B =
      ↑(central N p t D m A B) := by
  simp only [slabBound,Duo.val,Band.val,central,cut_val,Nat.mul_eq,Nat.add_eq,
    Int.natCast_mul,Int.natCast_add,up_val,mul_pos_iff_of_pos_left (show (0:ℤ) < N by omega)]
  rfl

