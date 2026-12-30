module

public import PeakReview.Proofs.MixedFirst

/-! The six mixed widths are accumulated from left to right. A tie preserves the earlier coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Fast


def Six.sorted (c : Six) := c.z.good ∧ c.v.good ∧ c.a.good ∧ c.b.good

theorem sorted_of_keep {c : Six} {d : ℕ} {u s : Bool}
    (h : c.keep d u s) : (c.reading u s).c.sorted := by
  simp only [Six.keep,Reduced.good,View.open,Bool.and_eq_true] at h
  exact ⟨h.1.1.2.1.1.1,h.2.1.2,h.1.2.1.1.2,h.1.2.1.2⟩

def width (w : ℕ) (x : Band) := w *ₙ (x.h -ₙ x.l)

def choose (p : ℕ × Fin 6) (v : ℕ) (i : Fin 6) : ℕ × Fin 6 :=
  (big p.1 v,bif Nat.ble v p.1 then p.2 else i)

def Six.argmax (c : Six) :=
  let p := (width 4 c.z.x,(0:Fin 6))
  let p := choose p (width 4 c.z.y) 1
  let p := choose p (width 3 c.v.x) 2
  let p := choose p (width 3 c.v.y) 3
  let p := choose p (width 8 c.a) 4
  (choose p (width 8 c.b) 5).2

def challenge (f : Fin 6 → ℤ) (i j : Fin 6) := if f i < f j then j else i

def leader (f : Fin 6 → ℤ) (p : ℕ × Fin 6) (i : Fin 6) := p.2 = i ∧ (p.1:ℤ) = f i

theorem leader_step {f : Fin 6 → ℤ} {p : ℕ × Fin 6} {v : ℕ} {i j : Fin 6}
    (h : leader f p i) (hv : (v:ℤ) = f j) :
    leader f (choose p v j) (challenge f i j) := by
  unfold leader choose challenge
  simp only [Bool.cond_eq_ite,Nat.ble_eq,← hv,← h.2,big_nat,h.1,Int.ofNat_lt]
  rcases lt_or_ge p.1 v with he|he
  · simp [he,he.not_ge,max_eq_right he.le]
    exact hv
  simp [he,he.not_gt]
  exact h.2

theorem width_val (w : ℕ) {x : Band} (h : x.good) :
    (width w x : ℤ) = (w:ℤ)*(x.val.hi-x.val.lo) := by
  rw [width,Nat.mul_eq,Nat.sub_eq,Int.natCast_mul,Int.natCast_sub ((good_iff x).mp h)]
  rfl

def weights : Fin 6 → ℤ := ![4,4,3,3,8,8]

theorem pivot_eq {c : Six} (h : c.sorted) : pivotI weights c.val = c.argmax := by
  let f := fun i => weights i * ((c.val i).hi-(c.val i).lo)
  obtain ⟨hz,hv,ha,hb⟩ := h
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp hv
  have h₀ : leader f (width 4 c.z.x,0) 0 := ⟨rfl,width_val 4 hx⟩
  have h₁ := leader_step (j := 1) h₀ (width_val 4 hy)
  have h₂ := leader_step (j := 2) h₁ (width_val 3 hv)
  have h₃ := leader_step (j := 3) h₂ (width_val 3 hw)
  have h₄ := leader_step (j := 4) h₃ (width_val 8 ha)
  have h₅ := leader_step (j := 5) h₄ (width_val 8 hb)
  change (List.finRange 6).foldl (challenge f) 0 = _
  rw [show List.finRange 6 = [0,1,2,3,4,5] by decide]
  simp only [List.foldl_cons,List.foldl_nil,show challenge f 0 0 = 0 by simp [challenge]]
  exact h₅.1.symm

