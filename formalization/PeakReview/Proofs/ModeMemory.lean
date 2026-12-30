module

public import PeakReview.Proofs.Physical

/-! Recovering the actual files, including the strip retained across a wait. -/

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

def fileStep (D : ℝ) (M : Memory) (v : Point) : Mode → Memory
  | .reset => fresh D v
  | .follow => recordStep M v
  | .wait => ⟨lastTwo D M v,v,0,0,.waiting⟩
  | .delay => ⟨lastTwo D M v,v,(-D * StatePeaks.gain (D • M.z) v) • v,translation (D • M.z) v,.delayed⟩
  | .pick force => centering (selectFiles D M v force) v

theorem decoded_step (large : Bool) (D : ℝ) (M : Memory) (v : Point) :
    onlineStep large D M v = fileStep D M v (choose large D (decode M) v) := by
  cases large
  · simp only [onlineStep,mediumStep,choose,decode,false_or,Bool.false_eq_true,ite_false,ite_true]
    by_cases h : M.phase = .centering
    · simp only [h,true_and,ite_true]
      split <;> rfl
    simp only [h,false_and,ite_false]
    by_cases he : waitTest D (D • M.z) v <;> simp only [he,ite_true,ite_false] <;> rfl
  simp only [onlineStep,largeStep,choose,decode,true_or,true_and,reduceCtorEq,ite_false,ite_true]
  split
  · rfl
  by_cases hd : M.phase = .delayed <;> by_cases hn : nowTest D (D • M.z) v <;>
    simp only [hd,hn,ite_true,ite_false] <;> split_ifs <;> rfl

theorem mem_move (hb : r.bounded = true) (t : ℕ) :
    mem r (t+1) = fileStep r.D (mem r t) (r.x (t+1)) (mode r t) := by
  rw [mem_next,decoded_step,mode,of_stored hb]

theorem mem_z (hb : r.bounded = true) (t : ℕ) : (mem r t).z = r.x t := by
  rw [←at_z,of_stored hb];rfl

theorem mem_u (hb : r.bounded = true) (t : ℕ) : (mem r t).u = (r.atTime t).u := by
  rw [of_stored hb];rfl

theorem mem_rows (hb : r.bounded = true) (t : ℕ) : (r.atTime t).F = readRows (mem r t).files := by
  rw [of_stored hb];rfl

theorem follow_record (hb : r.bounded = true) (h : mode r t = .follow) :
    mem r (t+1) = recordStep (mem r t) (r.x (t+1)) := by
  rw [mem_move hb,h];rfl

def strip (r : Run) (t : ℕ) (i : Fin 2) (p : Point) :=
  |p ⬝ᵥ r.x t-(r.x (t+1)-(r.atTime t).u) i| ≤ 1

theorem true_strip (hr : r.valid) (t : ℕ) (i) : strip r t i (r.A i) := by
  have hh := (norm_iff zero_le_one).mp (plays hr t) i
  rw [Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub,sub_right_comm,abs_sub_comm] at hh
  exact hh

/-- One retained observation. On a full history keep every earlier constraint here. -/
def last (r : Run) (t : ℕ) : Rows 2 :=
  if r.bounded then fun i => {p | inside ((mem r t).files i).first p}
  else (r.atTime t).F

theorem last_sub (r : Run) (t : ℕ) (i) : (r.atTime t).F i ⊆ last r t i := by
  unfold last
  split
  next hb => rw [mem_rows hb];exact fun _ hp => hp.2.1
  exact Set.Subset.rfl

theorem recently (hp : p ∈ recent r t i) : p ∈ last r t i ∧ strip r t i p := by
  unfold recent at hp
  unfold last
  split
  next hb =>
    rw [ite_eq_left hb] at hp
    have hh := seen_iff.mp hp.2.1
    rw [mem_z hb,mem_u hb] at hh
    exact ⟨hp.2.2.1,hh⟩
  next hb =>
    rw [ite_eq_right hb,full,at_z] at hp
    exact hp

