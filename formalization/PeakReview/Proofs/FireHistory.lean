module

public import PeakReview.Proofs.Events

/-! Matching the history-dependent stop to the event on the actual tape. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D : ℝ} {x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Fire

open Store Coeff

variable {A : Plant 2} {w : Noise 2} {r u : Tape} {k l t : ℕ} {b : Bool}

def fullTape (D : ℝ) (K : Policy 2) (A : Plant 2) (w : Noise 2) : Tape :=
  ⟨D,A,w,state K A w 0,info D K A w⟩
def log (K : Policy 2) (A : Plant 2) (w : Noise 2) (t : ℕ) :=
  past K (path K A w 0 t)

theorem log_next (K : Policy 2) (A : Plant 2) (w : Noise 2) (t : ℕ) :
    log K A w (t+1) = log K A w t ++
      [⟨state K A w 0 t,state K A w 0 (t+1)-command K A w t⟩] := by
  rw [log,path_succ,past_snoc K (path_ne _ _ _ _ _)]
  rfl

theorem record_before :
    StatePeaks.previous (log K A w t) = state K A w 0 (t-1) ∧
    (log K A w t).dropLast = log K A w (t-1) := by
  cases t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t => simp [log_next,StatePeaks.previous]

theorem event_iff :
    fires D (log K A w t) (state K A w 0 t) i ↔ (fullTape D K A w).event t i := by
  rw [fires,record_before.1,record_before.2];rfl

theorem already_next (D : ℝ) (o : List (Observation 2)) (a : Observation 2) :
    already D (o++[a]) ↔ already D o ∨ ∃ i, fires D o a.regressor i := by
  constructor
  · rintro ⟨⟨j,hj⟩,i,hi⟩
    simp only [List.length_append,List.length_singleton] at hj
    simp only [List.get_eq_getElem,List.take_append_of_le_length (Nat.le_of_lt_succ hj)] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht|ht
    · rw [List.getElem_append_left ht] at hi
      exact .inl ⟨⟨j,ht⟩,i,hi⟩
    subst j
    simp only [List.take_length,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at hi
    exact .inr ⟨i,hi⟩
  rintro (⟨⟨j,hj⟩,i,hi⟩|⟨i,hi⟩)
  · refine ⟨⟨j,by simp;omega⟩,i,?_⟩
    simp only [List.get_eq_getElem,List.take_append_of_le_length hj.le,List.getElem_append_left hj]
    exact hi
  refine ⟨⟨o.length,by simp⟩,i,?_⟩
  simp only [List.get_eq_getElem,List.take_append_of_le_length le_rfl,List.take_length,
    List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  exact hi

theorem fresh_iff :
    ¬already D (log K A w t) ↔ quiet (fullTape D K A w) t := by
  induction t with
  | zero => exact iff_of_true (by simp [log,past,already]) (quiet_zero _)
  | succ t ih =>
    rw [log_next,already_next,not_or,ih,quiet_next]
    simp only [not_exists,event_iff]

theorem corrected_eq {o : List Point} (hp : populated (rowsAt (prior 2 D) (corrected D) o)) (i) :
    let l := past (corrected D) o
    let z := lastState o
    corrected D o i = coefficients (rowsAt (prior 2 D) (corrected D) o) z i -
      if ¬already D l ∧ fires D l z i then shift D (StatePeaks.previous l) z i else 0 := by
  dsimp only
  conv => lhs;rw [corrected,compile]
  dsimp only
  split
  · rfl
  next hh => exact (hh hp).elim

theorem full_change (ha : fits (prior 2 D) A) (hw : legal w) (t : ℕ) :
    let K := corrected D
    command K A w t = coefficients (info D K A w t) (state K A w 0 t)-change (fullTape D K A w) t := by
  intro K
  funext i
  have he := corrected_eq (pop_of_fits (fits_path (corrected D) 0 ha hw t)) i
  change command K A w t i = coefficients (info D K A w t) (state K A w 0 t) i -
    (if ¬already D (log K A w t) ∧ fires D (log K A w t) (state K A w 0 t) i then
      shift D (StatePeaks.previous (log K A w t)) (state K A w 0 t) i else 0) at he
  simp only [fresh_iff,event_iff,record_before.1] at he
  exact he

