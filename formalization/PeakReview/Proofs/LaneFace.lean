module

public import PeakReview.Proofs.LaneSweep
public import PeakReview.Proofs.MiddleStart

/-! A necessary parameter boundary at any reachable failure, extended outwards to each containing cell. -/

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


open E7 Depth Mesh.Normal
local notation "N₀" => tScale

theorem endpoint_domain (hi : middle i) (h : Endpoint i t) :
    1 ≤ (t 8).lo ∧ (t 8).hi ≤ 3*N₀/4 ∧ 0 ≤ (t 0).lo ∧ 0 ≤ (t 1).lo := by
  obtain ⟨y,hy,he,_⟩ := h
  have hs := Check.sub_trans (reached hy).1 (subTerm he)
  obtain ⟨hp,_,_,_,_,_,_,_,_,hq,hq'⟩ := root_limits i hi
  have ht := hs 8
  refine ⟨?_,ht.2.2.trans_eq hq',(hp 0).trans (hs 0).1,(hp 1).trans (hs 1).1⟩
  exact le_trans (show 1 ≤ (termRoot i 8).lo by rw [hq];decide) ht.1

def qcap (d : ℕ) (c : Cell 9) : Prop :=
  if d=2 then 3*N₀*N₀ ≤ (2*N₀-(c 8).lo+1)*max (c 0).hi (c 1).hi
  else N₀*N₀ ≤ ((c 8).hi+1)*max (c 0).hi (c 1).hi

def qbase (d : ℕ) (c : Cell 9) : Prop :=
  if d=2 then max 0 ((c 8).lo-1)*max (c 0).lo (c 1).lo ≤ N₀*N₀
  else 2*(max (c 2).lo (c 3).lo - N₀) ≤ (c 8).hi+1

theorem face (hi : middle i)
    (ht : Endpoint i t) (hc : subcell c t) : qcap (i.val/8) c ∨ qbase (i.val/8) c := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := endpoint_domain hi ht
  have mq := hc 8
  have h₅ : 0 ≤ lower (initZ i t) := h₃.trans (le_max_left _ _)
  have h₆ : lower (initZ i t) ≤ max (c 0).hi (c 1).hi := max_le_max
    ((hc 0).2.1.trans (hc 0).2.2) ((hc 1).2.1.trans (hc 1).2.2)
  unfold qcap qbase
  rcases hi with hd|hd
  · rw [hd,ite_eq_right (by decide : ¬(1:ℕ) = 2),ite_eq_right (by decide : ¬(1:ℕ) = 2)]
    rcases faceOne hd (ht.all 8) with ha|ha
    · exact .inl (ha.trans (mul_le_mul (by omega) h₆ h₅ (by omega)))
    right
    have h₇ : max (c 2).lo (c 3).lo ≤ upper (initV i t) := max_le_max
      ((hc 2).1.trans (hc 2).2.1) ((hc 3).1.trans (hc 3).2.1)
    omega
  rw [hd,ite_eq_left rfl,ite_eq_left rfl]
  rcases faceTwo hd (ht.all 8) with ha|ha
  · exact .inl (ha.trans (mul_le_mul (by omega) h₆ h₅ (by unfold tScale at *;omega)))
  right
  have h₇ : max (c 0).lo (c 1).lo ≤ upper (initZ i t) := max_le_max
    ((hc 0).1.trans (hc 0).2.1) ((hc 1).1.trans (hc 1).2.1)
  have h₈ : 0 ≤ upper (initZ i t) := h₃.trans ((hc 0).2.1.trans (le_max_left _ _))
  exact (mul_le_mul_of_nonneg_left h₇ (le_max_left 0 ((c 8).lo-1))).trans
    ((mul_le_mul_of_nonneg_right (by omega : max 0 ((c 8).lo-1) ≤ (t 8).hi-1) h₈).trans ha)


def upperZ (s : Nine n) := max (s 0).hi (s 1).hi
def lowerZ (s : Nine n) := max (s 0).lo (s 1).lo
def lowerV (s : Nine n) := max (s 2).lo (s 3).lo

def capTest (d : ℕ) (s : Nine n) :=
  if d=2 then 3298534883328 ≤ᵥ (2097152-(s 8).lo+1)*upperZ s
  else 1099511627776 ≤ᵥ ((s 8).hi+1)*upperZ s

def baseTest (d : ℕ) (s : Nine n) :=
  if d=2 then (max 0 ((s 8).lo-1))*lowerZ s ≤ᵥ 1099511627776
  else (lowerV s-1048576).scale 2 ≤ᵥ (s 8).hi+1

theorem capTest_ok {d : ℕ} (s : Nine n) (h : qcap d (read9 s j)) : (capTest d s).val j := by
  unfold qcap at h
  unfold capTest upperZ
  split at h
  next hd =>
    rw [ite_eq_left hd,Number.val_le,Number.val_mul,Number.val_max]
    exact decide_eq_true h
  next hd =>
    rw [ite_eq_right hd,Number.val_le,Number.val_mul,Number.val_max]
    exact decide_eq_true h

theorem baseTest_ok {d : ℕ} (s : Nine n) (h : qbase d (read9 s j)) : (baseTest d s).val j := by
  unfold qbase at h
  unfold baseTest lowerZ lowerV
  split at h
  next hd =>
    rw [ite_eq_left hd,Number.val_le,Number.val_mul,Number.val_max,Number.val_max]
    exact decide_eq_true h
  next hd =>
    rw [ite_eq_right hd,Number.val_le,Number.val_scale,Number.val_diff,Number.val_max]
    exact decide_eq_true h

def boundary (i : Fin 32) (hi : middle i) : Retain i where
  test := fun s => capTest (i.val/8) s ∨ᵥ baseTest (i.val/8) s
  sound := by
    rintro n s j ⟨z,hz,hc,_⟩
    apply Bool.or_eq_true_iff.mpr
    exact (face hi hz hc).imp (capTest_ok s) (baseTest_ok s)

