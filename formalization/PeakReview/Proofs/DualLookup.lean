module

public import PeakReview.Proofs.DirectionCases

/-! Evaluating the row address before lookup lets the kernel reuse entries across a proof tree. Each evaluation agrees with the simple checker. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Dual

def strictRow : ℕ → (ℕ → Row) → Row
  | 0,f => f 0
  | k+1,f => f (Nat.succ k)

def getS (f : Bank) (b : Box) (k : ℕ) : Row :=
  bif Nat.blt k 512 then f k
  else bif Nat.blt k 576 then strictRow (Nat.mod k 64) (bound b)
  else strictRow (Nat.mod k 64) (fun i =>
    strictRow (Nat.mod (Nat.div (Nat.sub k 576) 64) 64) (corner b i))

def termS (f : Bank) (b : Box) (k : ℕ) : Row :=
  (strictRow (Nat.land k 8191) (getS f b)).times
    (Nat.shiftLeft (Nat.land (Nat.shiftRight k 19) 35184372088831)
      (Nat.land (Nat.shiftRight k 13) 63))

def collS (f : Bank) (b : Box) : ℕ → ℕ → Row → Row
  | 0,_,r => r
  | j+1,k,r => strictRow (Nat.shiftRight k 64) (fun q => collS f b j q (r.plus (termS f b k)))

def evalS (f : Bank) : Plan → Box → Bool
  | .tip k, b => Row.refutes count (collS f b (Nat.land k 255) (Nat.shiftRight k 8) Row.blank)
  | .cut i v l r, b => evalS f l (setHi b i v) && evalS f r (setLo b i v)

theorem strictRow_eq (i : ℕ) (f : Bank) : strictRow i f = f i := by cases i <;> rfl

theorem getS_eq (f : Bank) (b : Box) (k : ℕ) : getS f b k = get f b k := by
  simp only [getS,get,strictRow_eq]

theorem termS_eq (f : Bank) (b : Box) (k : ℕ) : termS f b k = term f b k := by
  simp only [termS,term,strictRow_eq,getS_eq]

theorem collS_eq (f : Bank) (b : Box) (j k : ℕ) (x : Row) :
    collS f b j k x = collect f b j k x := by
  induction j generalizing k x with
  | zero => rfl
  | succ j ih => simp only [collS,collect,strictRow_eq,ih,termS_eq]

theorem evalS_eq (f : Bank) (a : Plan) (b : Box) : evalS f a b = run f a b := by
  induction a generalizing b with
  | tip k => simp only [evalS,run,verify,collS_eq]
  | cut i v l r h g => simp only [evalS,run,h,g]

namespace Directions

def EmptyBox (c : Case) (b : Box) := ∀ p, Proper p → Satisfies p (table c) → Inside p b → False

variable {c : Case} {b : Box}

theorem EmptyBox.test (a : Plan) (he : evalS (pick (table c)) a b) : EmptyBox c b := by
  rw [evalS_eq] at he
  exact fun _ hp hg hb => infeasible hp hg hb he

theorem EmptyBox.join (i k : ℕ) (hl : EmptyBox c (setHi b i k)) (hr : EmptyBox c (setLo b i k)) :
    EmptyBox c b := by
  intro p hp hg hb
  exact (hb.split i k).elim (hl p hp hg) (hr p hp hg)

theorem EmptyBox.done (h : EmptyBox c (seed c)) : rejects c := by
  intro p hp hb hg
  apply h p hp _ (inside hb)
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact buffer_valid hp hb
  exact hg t ht

