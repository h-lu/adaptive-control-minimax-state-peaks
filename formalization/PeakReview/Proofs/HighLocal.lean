module

public import PeakReview.Proofs.HighPass

/-! All first closing reasons in the high-slope subdivision. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

namespace High

variable {B : Box} {M N : ℚ}

theorem Region.last (h : Region B p M N) (hr : (B.last M N).isSome)
    (hy : p.e*p.v ≤ 3/4+p.f*p.s) : p.htest := by
  have hf := h.d.af.trans h.frange.2
  rw [Box.last] at hr
  split at hr
  next he =>
    exact ((real_lt he).not_ge (h.y_bound.1.trans (hy.trans h.g_bound))).elim
  split at hr
  next hs =>
    exact highCorner p h.actual h.high hy (.inl (h.s_bound.trans (by simpa using real_le hs)))
  split at hr
  next he =>
    have hb := real_le he
    push_cast at hb
    exact highCorner p h.actual h.high hy (.inr
      (hb.trans (min_le_min h.frange.1 h.erange.1)))
  split at hr
  next he => exact h.pass hy h.loss_bounds hf he
  split at hr
  next he =>
    split at hr
    next hp =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp hp
      rcases h.alternatives he.1 he.2.1 he.2.2 with hl|hl
      · have hz : (0:ℝ) ≤ B.aligned M N := by
          rw [Box.aligned];push_cast
          exact le_max_of_le_left h.loss_bounds.1
        exact h.pass hy ⟨hz,hl⟩ hf ha
      exact h.pass hy h.loss_bounds hl hb
    contradiction
  contradiction

theorem Live.ok (h : Live B p) (he : B.accept.isSome) : p.excess ≤ 0 := by
  obtain ⟨M,N,hr,hf⟩ := h.region
  rw [hf] at he
  obtain ⟨ht,hb⟩ := hr.final_tests he
  exact h.d.rising h.high (hr.last ht) hb

theorem highLocal : Claim.highLocal := by
  intro c reason hu he p hp hi hc
  let B : Box := ⟨c⟩
  have h : Live B p := ⟨hu,hc,hp,hi⟩
  exact h.ok (by rw [←B.agree];exact Option.isSome_iff_exists.mpr ⟨_,he⟩)

