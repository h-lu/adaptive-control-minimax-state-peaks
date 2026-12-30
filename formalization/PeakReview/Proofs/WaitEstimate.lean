module

public import PeakReview.Proofs.WaitCap

/-! The scalar projection budget for each of the three waiting tests. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

def Waiting (d : Pair) (q : ℝ) :=
  (|d.X| ≤ 1+q/2 ∧ |d.Y| ≤ 1+q/2) ∨ |d.X|+|d.Y| ≤ 2 ∨ |d.Z| ≤ 1

theorem Waiting.flip (h : d.Waiting q) : d.flip.Waiting q := by
  rw [Waiting,flip_X,flip_Y,abs_neg,abs_neg];exact h

theorem Waiting.rev (h : d.Waiting q) : d.rev.Waiting q := by
  rw [Waiting,rev_X,rev_Y,abs_neg,abs_neg]
  simpa only [Pair.rev,abs_neg,Waiting] using h

theorem Good.wait_signed (H : d.Good) (hq : 1/2 ≤ q) (hq' : q ≤ 3/4)
    (hw : d.Waiting q) (hs : |d.s| ≤ q) (hs₀ : 0 ≤ d.s) :
    d.g ≤ 2+(2-d.U)*q+d.a*|d.s| := by
  rw [abs_of_nonneg hs₀] at hs ⊢
  by_contra! hn
  have h : d.Excess q := ⟨H,hq,hq',hs₀,hs,hn⟩
  rcases hw with ⟨hx,hy⟩|hw|hz
  · exact h.cap hx hy
  · exact h.sum hw
  have h₀ := H.zero_upper hz
  rw [abs_of_nonneg hs₀] at h₀
  exact h.bad.not_ge h₀

theorem Good.wait_upper (H : d.Good) (hq : 1/2 ≤ q) (hq' : q ≤ 3/4)
    (hw : d.Waiting q) (hs : |d.s| ≤ q) :
    d.g ≤ 2+(2-d.U)*q+d.a*|d.s| := by
  rcases le_total 0 d.s with hs₀|hs₀
  · exact H.wait_signed hq hq' hw hs hs₀
  have hh := H.flip.wait_signed hq hq' hw.flip (by simpa using hs) (by simpa using hs₀)
  rw [flip_s,flip_g,abs_neg] at hh
  exact hh

theorem Good.wait (H : d.Good) (hq : 1/2 ≤ q) (hq' : q ≤ 3/4)
    (hw : d.Waiting q) (hs : |d.s| ≤ q) :
    |d.g| ≤ 2+(2-d.U)*q+d.a*|d.s| := by
  have hh := H.rev.wait_upper hq hq' hw.rev (by simpa using hs)
  rw [rev_s,rev_g,abs_neg] at hh
  exact abs_le.mpr ⟨neg_le.mp hh,H.wait_upper hq hq' hw hs⟩

theorem ordered_wait (h : waitTest D B.z B.x) : (ordered B B.i).Waiting (1/D) := by
  rw [Waiting,ordered_X,ordered_Y,←Plane.Gain.sum_abs]
  exact h.imp (fun hh => ⟨(abs_coord _ _).trans hh,(abs_coord _ _).trans hh⟩)
    (Or.imp_right (fun hh => (abs_coord _ _).trans hh.1))

