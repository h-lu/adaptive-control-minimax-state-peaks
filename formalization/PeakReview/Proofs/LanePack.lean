module

public import PeakReview.Proofs.LanePivot
public import PeakReview.Proofs.LaneExpand

/-! Packing two nonnegative endpoints into each input field. Reading is defined on every natural number, even an invalid candidate. -/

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


abbrev Words := Fin 9 → ℕ

def unpack (x : ℕ) : ZI :=
  ⟨↑(x%2^24 : ℕ),↑(x/2^24%2^24 : ℕ)⟩

def decode (s : Words) (j : ℕ) : Cell 9 :=
  fun k => unpack (read (s k) j)

def halfWord (n x k : ℕ) : Number n :=
  Number.field n (part n (truncate n x) k 24 +ₗ repeatWord n U)

def pairWord (n x : ℕ) : Band n := ⟨halfWord n x 0,halfWord n x 24⟩

def batch (n : ℕ) (u : Words) : Nine n := fun k => pairWord n (u k)

theorem half_read (x k : ℕ) (hj : j < n) (hk : k+24 ≤ 64) :
    (halfWord n x k).val j = ↑(read x j/2^k%2^24 : ℕ) := by
  have ht := (truncated n x).part hk
  have hs := ht.add (repeated n (by decide : U < B)) (fun i _ => by
    have := Nat.mod_lt (read x i/2^k) (show 0 < 2^24 by decide)
    norm_num [U,B] at *;omega)
  change ↑(read (part n (truncate n x) k 24 +ₗ repeatWord n U) j) - (U:ℤ) = _
  rw [hs.digit hj,Nat.cast_add,add_sub_cancel_right]

theorem pair_read (x : ℕ) (hj : j < n) : (pairWord n x).get j = unpack (read x j) := by
  rw [pairWord,band_get,half_read _ _ hj (by decide),half_read _ _ hj (by decide),pow_zero,
    Nat.div_one];rfl

theorem batch_read (s : Words) (hj : j < n) : read9 (batch n s) j = decode s j :=
  funext fun k => pair_read (s k) hj

def combine (n : ℕ) (s t : Words) : Words := fun k => twoWords n (s k) (t k)
def skip (s : Words) (n : ℕ) : Words := fun k => tailBy (s k) n

theorem combine_read (s t : Words) (j : ℕ) :
    decode (combine n s t) j = if j<n then decode s j else decode t (j-n) := by
  funext k
  split
  next h => simp only [decode,combine,two_read,ite_eq_left h]
  next h => simp only [decode,combine,two_read,ite_eq_right h]

theorem skip_read (s : Words) (n j : ℕ) :
    decode (skip s n) j = decode s (n+j) := by
  funext k;rw [decode,skip,tail_read];rfl

def Misses (i : Fin 32) (n : ℕ) (s : Words) := ∀ j, j<n → ¬ Depth.Risk i (decode s j)

theorem Misses.zero (i : Fin 32) (s : Words) : Misses i 0 s :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem Misses.append {s t : Words} {m : ℕ} (hs : Misses i n s) (ht : Misses i m t) :
    Misses i (n+m) (combine n s t) := by
  intro j hj
  rw [combine_read]
  split
  next h => exact hs j h
  exact ht _ (by omega)

theorem Misses.slice {s : Words} {m d : ℕ} (h : Misses i n s) (hd : d+m ≤ n) :
    Misses i m (skip s d) := by
  intro j hj
  rw [skip_read]
  exact h _ (by omega)

