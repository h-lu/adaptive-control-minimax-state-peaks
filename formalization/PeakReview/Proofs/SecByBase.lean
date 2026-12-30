module

public import PeakReview.Proofs.SecWitness

/-! Independent checks for the four prescribed base regions of the wide positive orientation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse.Pack.Section

def baseRoots (z : SecKey) (b : SecBase) : List SectionRoot :=
    ((clipList (startCube 4) b.cuts).toList).flatMap fun c =>
      let halves := if z.zone = 0 then [(0 : LF)] else [lk+lp-lc,lc-lk-lp]
      halves.flatMap fun f =>
        (Poly.Lattice.clip c f).toList.flatMap fun d =>
          (pieces d z.zone (b.ranges 0)).flatMap fun (p,x) =>
            (pieces p z.zone (b.ranges 1)).flatMap fun (u,y) =>
              (cones u).map fun v => ⟨v,x,y,b.lower⟩



def slice (z : SecKey) (i : ℕ) :=
  (sectionBases z)[i]?.toList.flatMap (baseRoots z)

def piece (z : SecKey) (i : ℕ) (ws : List SectionWitness) : Bool :=
  !(slice z i).isEmpty && verify geometric z (slice z i) ws

def complete (z : SecKey) (i : ℕ) :=
  (slice z i).length > 0 ∧ ∀ r ∈ slice z i, ∃ w, checkSection z r 8 r.vertices w = true

theorem piece_ok {z : SecKey} {i : ℕ} {ws : List SectionWitness} (h : piece z i ws = true) :
    complete z i := by
  rw [piece,Bool.and_eq_true] at h
  refine ⟨?_,verify_ok geometric_valid h.2⟩
  have hn := h.1
  cases he : slice z i with
  | nil => rw [he] at hn; contradiction
  | cons => simp

theorem four {z : SecKey} (h : (sectionBases z).length = 4)
    (h₀ : complete z 0) (h₁ : complete z 1) (h₂ : complete z 2) (h₃ : complete z 3) :
    holds z := by
  have he : roots z = slice z 0 ++ slice z 1 ++ slice z 2 ++ slice z 3 := by
    change (sectionBases z).flatMap (baseRoots z) = _
    unfold slice
    generalize sectionBases z = xs at h ⊢
    obtain _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,t⟩⟩⟩⟩⟩ := xs <;> simp at h
    simp
  unfold holds
  rw [roots_eq,he]
  constructor
  · simp only [List.length_append]
    have := h₀.1
    omega
  intro r hr
  simp only [List.mem_append] at hr
  rcases hr with ((ha|hb)|hc)|hd
  · exact h₀.2 _ ha
  · exact h₁.2 _ hb
  · exact h₂.2 _ hc
  exact h₃.2 _ hd

