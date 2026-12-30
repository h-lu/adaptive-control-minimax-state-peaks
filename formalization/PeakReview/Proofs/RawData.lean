module

public import PeakReview.Proofs.LateBlock

/-! The two most recent physical strips, with a virtual zero strip at restart. -/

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

def before (r : Run) (t : ℕ) :=
  (r.large = false ∧ (r.atTime t).phase = .waiting) ∨
  (r.large = true ∧ (r.atTime t).phase = .delayed)

theorem before.not_center (h : before r t) : (r.atTime t).phase ≠ .centering := by
  rcases h with h|h <;> rw [h.2] <;> decide

def both (r : Run) (t : ℕ) (i : Fin 2) (p : Point) :=
  p ∈ box 2 r.D ∧ p ∈ last r t i ∧ strip r t i p

theorem both_update (h : before r t) (hp : p ∈ update (r.atTime t).F (r.x t)
    (r.x (t+1)-(r.atTime t).u) i) : both r t i p :=
  ⟨pre_box h.not_center _ hp.1,last_sub _ _ _ hp.1,hp.2⟩

theorem both_recent (h : before r t) (hp : p ∈ recent r t i) : both r t i p :=
  ⟨recent_box h.not_center _ hp,recently hp⟩

theorem both_true (hr : r.valid) (t : ℕ) (i) : both r t i (r.A i) :=
  ⟨hr.2.1 i,last_sub _ _ _ (retained hr t i),true_strip hr t i⟩

structure Raw (r : Run) (t : ℕ) (z : Point) (lam : ℝ) : Prop where
  coord : z = r.Z t ∨ z = 0
  cmd : (r.atTime t).u = (-r.D*lam) • r.x t
  rows : ∀ i p, both r t i p → normRow r.D p ∈ single z (r.x t) i
  wait : r.large = false → waitTest r.D z (r.x t) ∧ lam = 0
  delay : r.large = true → 2 ≤ r.D ∧ ‖z‖ ≤ r.D ∧ 1 < ‖r.x t‖ ∧
    ¬nowTest r.D z (r.x t) ∧ lam = StatePeaks.gain z (r.x t)

theorem at_start (hr : r.valid) (hm : r.large = false) (hw : (r.atTime t).phase = .waiting)
    (hx : ‖r.x t‖ ≤ 1) : Raw r t 0 0 := by
  refine ⟨.inr rfl,by rw [(wait_eq hw).1,mul_zero,zero_smul],?_,?_,by simp [hm]⟩
  · intro i p hp
    exact ⟨normalize (pos hr) hp.1,by rw [dotProduct_zero,zero_sub,abs_neg];exact (abs_coord _ _).trans hx⟩
  exact fun _ => ⟨.inr (.inl ((Gain.sum_le _).trans (by linarith))),rfl⟩

theorem norm_pre (hr : r.valid) (h : mode r t = .wait ∨ mode r t = .delay)
    (hp : both r (t+1) i p) : normRow r.D p ∈ single (r.Z (t+1)) (r.x (t+1)) i :=
  ⟨normalize (pos hr) hp.1,by rw [Run.Z,eval_norm (pos hr)];exact pre_strip h hp.2.1⟩

theorem raw_exists (hr : r.valid) (h : before r t) : ∃ z lam, Raw r t z lam := by
  rcases h with ⟨hm,hw⟩|⟨hl,hd⟩
  · cases t with
    | zero => exact ⟨_,_,at_start hr hm hw (by rw [Run.x,state_zero,norm_zero];exact zero_le_one)⟩
    | succ t =>
      have hh := hw
      rw [phase] at hh
      cases he : mode r t <;> rw [he] at hh <;> try contradiction
      · exact ⟨_,_,at_start hr hm hw (passes he).2⟩
      exact ⟨_,0,.inl rfl,by rw [(wait_eq hw).1,mul_zero,zero_smul],
        fun _ _ hp => norm_pre hr (.inl he) hp,fun _ => ⟨(passes he).2.2,rfl⟩,by simp [hm]⟩
  cases t with
  | zero => rw [zero] at hd;contradiction
  | succ t =>
    have he := was_delayed hd
    have hD : 2 ≤ r.D := by simpa [hl] using hr.1
    have hz : ‖r.Z (t+1)‖ ≤ r.D := by
      rw [Run.Z,norm_smul,Real.norm_eq_abs,abs_of_pos (pos hr)]
      exact mul_le_of_le_one_right (pos hr).le (large_wait hl (zero_before (.inr he)))
    exact ⟨r.Z (t+1),_,.inl rfl,by rw [advance,he];rfl,
      fun _ _ hp => norm_pre hr (.inr he) hp,by simp [hl],
      fun _ => ⟨hD,hz,(passes he).2.2.2.1,(passes he).2.2.2.2,rfl⟩⟩

