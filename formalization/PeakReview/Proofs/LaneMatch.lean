module

public import PeakReview.Proofs.LaneChildren

/-! Matching the active fields against an independently supplied list of cells, after an arbitrary field rearrangement. -/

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


variable {a b : Number n} {e : Test n} {s t' : Nine n}
  {v : Words} {m : ℕ} {l : List Move}

def testEq (e : Test n) (a b : Number n) :=
  a.ok && b.ok && Nat.beq (gate a.raw e.raw) (gate b.raw e.raw)

theorem tested (he : e.ok) (hj : j < n) (hp : e.val j) (ht : testEq e a b) :
    a.val j = b.val j := by
  simp only [testEq,Bool.and_eq_true,Nat.beq_eq] at ht
  have ha := a.valid ht.1.1
  have hb := b.valid ht.1.2
  have hx := ((e.valid he).gate ha.fields).digit hj
  have hy := ((e.valid he).gate hb.fields).digit hj
  rw [ht.2,hy,hp,Bool.cond_true,Bool.cond_true] at hx
  rw [←ha.val j hj,←hb.val j hj,hx]

def testBands (e : Test n) (s t : Nine n) := (List.finRange 9).all (fun k =>
  testEq e (s k).lo (t k).lo && testEq e (s k).hi (t k).hi)

theorem tested_bands (he : e.ok) (hj : j<n) (hp : e.val j) (ht : testBands e s t') :
    read9 s j = read9 t' j := by
  funext k
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht k (List.mem_finRange k))
  simp only [read9,Band.get,tested he hj hp ha,tested he hj hp hb]

def expand (n : ℕ) (l : List Move) (s : Words) : Words := fun k => inflate n l (s k)

def occupied (e : Test n) (m : ℕ) (l : List Move) :=
  Nat.beq (Nat.land e.raw (inflate n l (unitWord m))) e.raw

theorem has_origin (he : e.ok) (hj : j<n) (hp : e.val j) (ht : occupied e m l) :
    ∃ k, k<m ∧ ∀ s : Words, decode (expand n l s) j = decode s k := by
  have h₀ : read e.raw j = 1 := by
    rw [(show Data n _ _ from e.valid he).digit hj,hp];rfl
  have hh : read (e.raw &&& inflate n l (unitWord m)) j = 1 := by
    rw [show e.raw &&& inflate n l (unitWord m) = e.raw from Nat.beq_eq.mp ht,h₀]
  rw [read_and,h₀] at hh
  suffices h : read (inflate n l (unitWord m)) j = 1 by
    obtain ⟨k,hk,hw⟩ := origin l hj h
    refine ⟨k,hk,fun s => funext fun i => ?_⟩
    rw [decode,expand,hw];rfl
  have h : ∀ d, d<n → read (inflate n l (unitWord m)) d ≤ 1 := by
    clear ht hh
    induction l with
    | nil =>
      intro d _
      by_cases hd : d < m
      · rw [inflate,(ones m).digit hd]
      rw [inflate,above (ones m).lt (le_of_not_gt hd)];decide
    | cons p l ih =>
      intro d hd
      rw [inflate,select_read _ _ _ _ hd,stride_read]
      split
      · exact ih _ hd
      split
      · exact ih _ (by omega)
      decide
  exact le_antisymm (h j hj) (hh ▸ Nat.and_le_right)

def confirms (e : Test n) (s : Nine n) (m : ℕ) (v : Words) :=
  let l := schedule n 16 e.raw
  e.ok && occupied e m l && testBands e s (batch n (expand n l v))

theorem confirmed (hj : j<n) (hp : e.val j) (ht : confirms e s m v) :
    ∃ k, k<m ∧ read9 s j = decode v k := by
  dsimp only [confirms] at ht
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨he,ho⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨k,hk,hw⟩ := has_origin he hj hp ho
  exact ⟨k,hk,(tested_bands he hj hp hb).trans ((batch_read _ hj).trans (hw v))⟩

