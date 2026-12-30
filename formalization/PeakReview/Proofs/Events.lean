module

public import PeakReview.Proofs.AfterStep
public import PeakReview.Proofs.CoeffTrace

/-! The first event as a property of the recorded state and row history. -/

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

def quiet (u : Tape) (t : ℕ) := ∀ j < t, ∀ i, ¬u.event j i
def change (u : Tape) (t : ℕ) : Point := fun i =>
  if quiet u t ∧ u.event t i then shift u.D (u.x (t-1)) (u.x t) i else 0

theorem quiet_zero (u : Tape) : quiet u 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem quiet.mono (h : quiet u t) (hk : k ≤ t) : quiet u k :=
  fun _ hl => h _ (hl.trans_le hk)

theorem quiet_next : quiet u (t+1) ↔ quiet u t ∧ ∀ i, ¬u.event t i := by
  exact ⟨fun h => ⟨h.mono (Nat.le_succ _),h _ (Nat.lt_succ_self _)⟩,
    fun h l hl => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl)).elim (h.1 l) (fun he => he.symm ▸ h.2)⟩

theorem event_unique (hi : u.event t i) (hj : u.event t j) : i=j := by
  rcases cases i j with he|rfl
  · exact he
  have hb : 3 ≤ |u.x t (other i)| := hi.2.1.2.2.1
  have hh : |u.x t (other i)| ≤ 7/5 := hj.2.1.2.1
  linarith

theorem event_pos (he : u.event t i) (hz : u.x 0 = 0) : 0 < t := by
  have hb : 3 ≤ |u.x t (other i)| := he.2.1.2.2.1
  by_contra! ht
  rw [Nat.eq_zero_of_le_zero ht,hz,Pi.zero_apply,abs_zero] at hb
  linarith

theorem change_first (he : u.first t i) :
    change u t = shift u.D (u.x (t-1)) (u.x t) i • axis i := by
  funext j
  by_cases h : j=i
  · subst j;simp [change,axis,he.1,show quiet u t from he.2]
  have hn : ¬u.event t j := fun h' => h (event_unique h' he.1)
  simp [change,axis,h,hn]

theorem change_quiet (h : quiet u (t+1)) : change u t = 0 := by
  funext i
  simp [change,h _ (Nat.lt_succ_self t) i]

theorem change_after (he : u.event k i) (hk : k < t) : change u t = 0 := by
  have hn : ¬quiet u t := fun h => h _ hk _ he
  funext j
  simp [change,hn]

def same (r u : Tape) (t : ℕ) :=
  r.D = u.D ∧ ∀ k ≤ t, r.x k = u.x k ∧ r.F k = u.F k

theorem same.events (h : same r u t) (hk : k ≤ t) : r.event k i ↔ u.event k i := by
  obtain ⟨hx,hf⟩ := h.2 k hk
  obtain ⟨hy,hg⟩ := h.2 (k-1) (by omega)
  rw [Tape.event,Tape.event,Tape.radAt,Tape.radAt,Tape.radAt,Tape.radAt,h.1,hx,hf,hy,hg]

theorem same.silent (h : same r u t) (hq : quiet r t) : quiet u t :=
  fun _ hk _ he => hq _ hk _ ((h.events hk.le).mpr he)

