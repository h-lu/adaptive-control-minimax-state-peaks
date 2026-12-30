module

public import PeakReview.Proofs.TableBounds
public import PeakReview.Proofs.TopPower
public import PeakReview.Proofs.SignBit

/-! Four mixed-radix orderings. In each ordering the active degree is the most significant digit. -/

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

namespace Table

def places : Fin 4 → Expn 4 :=
  ![![63,1,7,21], ![1,36,4,12], ![1,4,84,28], ![1,4,28,84]]

def stepSize : Fin 4 → ℕ := ![63,36,84,84]

theorem lim {e : Expn 4} (h : e ≤ limits) :
    e 0 ≤ 3 ∧ e 1 ≤ 6 ∧ e 2 ≤ 2 ∧ e 3 ≤ 2 :=
  ⟨h 0,h 1,h 2,h 3⟩

theorem step_pos (j : Fin 4) : 0 < stepSize j := by fin_cases j <;> decide

theorem major (j : Fin 4) {e : Expn 4} (he : e ≤ limits) :
    e j * stepSize j ≤ index (places j) e ∧ index (places j) e < (e j+1)*stepSize j ∧
    index (places j) e < 252 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := lim he
  fin_cases j <;> simp [index,stepSize,places,Fin.sum_univ_four] <;> omega

set_option maxHeartbeats 800000 in
theorem places_inj (j : Fin 4) {u v : Expn 4} (hu : u ≤ limits) (hv : v ≤ limits)
    (h : index (places j) u = index (places j) v) : u = v := by
  obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := lim hu
  obtain ⟨hv₀,hv₁,hv₂,hv₃⟩ := lim hv
  funext i
  fin_cases j <;> simp [index,places,Fin.sum_univ_four] at h <;>
    fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

variable {p : SP 4} {m : ℕ}

theorem good (hp : Box p limits m) (hr : reduced p) (hm : 2*m < 2^32) (j : Fin 4) :
    Good p (2^32) (places j) :=
  ⟨hr,(Nat.mul_le_mul_left 2 hp.size).trans_lt hm,
    fun _ ha _ hb => places_inj j (hp.terms hr _ ha) (hp.terms hr _ hb)⟩

theorem determine (hp : Box p limits m) (hr : reduced p) (hm : 2*m < 2^32) (j : Fin 4) :
    detected 32 (stepSize j) (code (2^32) (places j) p.terms) = deg j p.terms 0 := by
  refine (good hp hr hm j).determine (by decide) (step_pos j) j ?_
  intro a ha
  have h := major j (hp.terms hr a ha)
  exact ⟨h.1,h.2.1⟩

theorem nonneg (hp : Box p limits m) (hr : reduced p) (hm : 2*m < 2^32)
    (hs : signs 31 252 (code (2^32) (places 3) p.terms) = true) : p.nonneg = true :=
  (good hp hr hm 3).nonneg (k := 31) (fun _ ha => (major 3 (hp.terms hr _ ha)).2.2) hs

