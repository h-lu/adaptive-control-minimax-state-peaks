module

public import PeakReview.Proofs.Translation
public import PeakReview.Proofs.RecordFile

/-! A common phase transition for full row sets and for stored files. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

inductive Mode where
  | reset
  | follow
  | wait
  | delay
  | pick (force : Bool)
deriving DecidableEq

def choose (large : Bool) (D : ℝ) (m : Book) (v : Point) : Mode :=
  if (large = true ∨ m.phase = .centering) ∧ ‖v‖ ≤ 1 then .reset
  else if m.phase = .centering then .follow
  else if large = false then
    if waitTest D (D • m.z) v then .wait else .pick false
  else if m.phase = .delayed then .pick false
  else if nowTest D (D • m.z) v then .pick true
  else .delay

def act (F : Rows 2) (v : Point) : Book := ⟨F,v,onRows F predict v,0,.centering⟩

def output (D : ℝ) (z v : Point) (H C : Rows 2) (P : Bool → Rows 2) : Mode → Book
  | .reset => startBook D v
  | .follow => act C v
  | .wait => ⟨H,v,0,0,.waiting⟩
  | .delay => ⟨H,v,(-D * StatePeaks.gain (D • z) v) • v,translation (D • z) v,.delayed⟩
  | .pick force => act (P force) v

def full (m : Book) (v : Point) := update m.F m.z (v-m.u)
def decode (M : Memory) : Book := ⟨readRows M.files,M.z,M.u,M.G,M.phase⟩
def onlineStep (large : Bool) (D : ℝ) := if large then largeStep D else mediumStep D

theorem complete_eq (large : Bool) (D : ℝ) (m : Book) (v : Point) :
    completeStep large D m v =
      output D m.z v (full m v) (full m v) (switchedRows D (full m v) m v)
        (choose large D m v) := by
  unfold choose completeStep
  dsimp only
  split_ifs <;> rfl

theorem reset_eq (D : ℝ) (v : Point) : decode (fresh D v) = startBook D v := by
  simp [decode,fresh,startBook]

theorem stored_eq (large : Bool) (D : ℝ) (M : Memory) (v : Point) :
    decode (onlineStep large D M v) =
      output D M.z v (readRows (lastTwo D M v)) (readRows (recordStep M v).files)
        (fun b => readRows (selectFiles D M v b)) (choose large D (decode M) v) := by
  cases large
  · simp (config := {instances := true}) only [onlineStep,mediumStep,choose,decode,false_or,
      Bool.false_eq_true,ite_false,ite_true]
    by_cases h : M.phase = .centering
    · simp only [h,true_and,ite_true]
      split
      · exact reset_eq _ _
      rfl
    simp only [h,false_and,ite_false]
    by_cases he : waitTest D (D • M.z) v <;> simp only [he,ite_true,ite_false] <;> rfl
  simp (config := {instances := true}) only [onlineStep,largeStep,choose,decode,true_or,true_and,reduceCtorEq,ite_false,ite_true]
  split
  · exact reset_eq _ _
  by_cases hd : M.phase = .delayed <;> by_cases hn : nowTest D (D • M.z) v <;>
    simp only [hd,hn,ite_true,ite_false] <;> split_ifs <;> rfl

theorem out_z (D : ℝ) (z v : Point) (H C : Rows 2) (P : Bool → Rows 2) (q : Mode) :
    (output D z v H C P q).z = v := by cases q <;> rfl

