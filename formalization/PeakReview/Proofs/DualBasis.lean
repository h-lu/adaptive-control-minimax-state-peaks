module

public import PeakReview.Proofs.DualRows

/-! The first 32 coordinates contain variables including the constant one. Products are interpreted in fixed positions. Symmetry is imposed by the index and the real interpretation uses the same input twice. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual


abbrev Point := ℕ → ℝ
abbrev count : ℕ := 1056

structure Proper (p : Point) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  one : p 0 = 1

def basis (p : Point) (j : Fin count) :=
  if j.val < 32 then p j.val
  else p ((j.val-32)/32) * p ((j.val-32)%32)

theorem Proper.basis_nonneg {p : Point} (h : Proper p) (j) : 0 ≤ basis p j := by
  unfold basis
  split
  · exact h.nonneg _
  exact mul_nonneg (h.nonneg _) (h.nonneg _)

theorem Proper.basis_one {p : Point} (h : Proper p) : basis p 0 = 1 := h.one

def place (i j : ℕ) : ℕ := Nat.add 32 (Nat.add (Nat.mul i 32) j)
def pair (i j : ℕ) : ℕ := bif Nat.ble i j then place i j else place j i

variable {p : Point} {i j : ℕ}

theorem single (p : Point) (hi : i < 32) :
    Row.denotes (basis p) (Row.atom i) (p i) := by
  let t : Fin count := ⟨i,lt_trans hi (by decide)⟩
  have h : basis p t = p i := ite_eq_left hi
  exact h ▸ Row.at_pos (basis p) t

theorem place_den (p : Point) (hi : i < 32) (hj : j < 32) :
    Row.denotes (basis p) (Row.atom (place i j)) (p i*p j) := by
  have ho : place i j = 32+(i*32+j) := rfl
  let t : Fin count := ⟨place i j,by unfold count;omega⟩
  have h : basis p t = p i*p j := by
    simp only [basis,t,ho,show ¬ 32+(i*32+j) < 32 by omega,ite_false]
    congr 1 <;> congr 1 <;> omega
  exact h ▸ Row.at_pos (basis p) t

theorem pair_den (p : Point) (hi : i < 32) (hj : j < 32) :
    Row.denotes (basis p) (Row.atom (pair i j)) (p i*p j) := by
  simp only [pair,Bool.cond_eq_ite]
  split
  · exact place_den p hi hj
  rw [mul_comm]
  exact place_den p hj hi

abbrev Good (p : Point) := Row.valid (basis p)
abbrev Means (p : Point) := Row.denotes (basis p)

theorem refute {x : Row} (hp : Proper p) (hg : Good p x)
    (he : Row.refutes count x) : False :=
  hg.absurd hp.basis_nonneg hp.basis_one he

