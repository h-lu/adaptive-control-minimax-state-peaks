module

public import PeakReview.Proofs.Couple

/-! Comparison through the first enabled trigger, including the post-action row sets. -/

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

theorem Coupled.successor (h : Coupled r u) (he : same r u t) :
    u.x (t+1) = r.x (t+1)-change u t := by
  obtain ⟨hx,hf⟩ := he.2 _ le_rfl
  rw [h.step, ((h.trace t).2.2.2.2.2.2 t le_rfl).1,hx,hf]

theorem Coupled.prefix_eq (h : Coupled r u) (hq : quiet r t) : same r u t := by
  induction t with
  | zero =>
    refine ⟨h.eqD,?_⟩
    intro k hk;rw [Nat.eq_zero_of_le_zero hk];exact h.start
  | succ t ih =>
    have he := ih (hq.mono (Nat.le_succ _))
    have hh : quiet u (t+1) := quiet_next.mpr
      ⟨he.silent (quiet_next.mp hq).1,fun i hi => (quiet_next.mp hq).2 i ((he.events le_rfl).mpr hi)⟩
    refine ⟨h.eqD,?_⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with ht|rfl
    · exact he.2 _ (Nat.le_of_lt_succ ht)
    exact ⟨by rw [h.successor he,change_quiet hh,sub_zero],h.rows _ (fun l hl => (he.2 l hl).1)⟩

theorem Coupled.first (h : Coupled r u) (he : r.first t i) :
    u.first t i ∧ u.F (t+1) = r.F (t+1) ∧
      u.x (t+1) = r.x (t+1)-shift r.D (r.x (t-1)) (r.x t) i • axis i := by
  have hh := h.prefix_eq he.2
  have ha : u.first t i := ⟨(hh.events le_rfl).mp he.1,hh.silent he.2⟩
  refine ⟨ha,(h.rows _ (fun l hl => (hh.2 l hl).1)).symm,?_⟩
  rw [h.successor hh,change_first ha,h.eqD,(hh.2 _ le_rfl).1,(hh.2 _ (Nat.sub_le _ _)).1]

/-- A bound on the scalar excess at each applicable ordered test along a single tape. -/
def control (r : Tape) := ∀ t i, Prefix r t →
  let p : Trial := ⟨r,t,i⟩
  p.excess ≤ 0 ∨ (r.event t i ∧ p.excess ≤ p.a/5)

theorem Coupled.prefix (h : Coupled r u) (hc : control r) (hq : quiet r t) : Prefix r t := by
  induction t with
  | zero =>
    refine ⟨h.trace 0,?_⟩
    intro j hj i
    simp [Nat.eq_zero_of_le_zero hj,(h.trace 0).2.2.2.1]
    linarith only [(h.trace 0).1]
  | succ t ih =>
    have h' := ih (hq.mono (Nat.le_succ _))
    refine ⟨h.trace _,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with ht|rfl
    · exact h'.safe _ (Nat.le_of_lt_succ ht)
    intro i
    have he := (hc t i h').resolve_right (fun he => (quiet_next.mp hq).2 _ he.1)
    exact unscale h'.pos (sub_nonpos.mp he)

