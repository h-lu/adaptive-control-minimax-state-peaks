module

public import PeakReview.Proofs.HighState

/-! Both tightening passes preserve the same real previous regressor. -/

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

theorem Live.zeta_bound (h : Live B p) (he : 1 ≤ 2*B.e) (hs : 1 < B.s)
    (hm : p.m ≤ M) : 0 < M ∧ decay (f₀ p) (e₀ p) ≤ B.zeta M := by
  have hl : 1 < (B.s:ℝ) := by simpa using real_lt hs
  obtain ⟨hh,hd⟩ := h.gap he
  obtain ⟨_,hp,_⟩ := h.d.motion hh (hl.trans_le h.srange.1)
  have hp' := hp.trans_le hm
  have hz := (h.d.d0 (by linarith : 0 < p.e)).2
  refine ⟨Rat.cast_pos.mp hp',?_⟩
  rw [Box.zeta];push_cast
  rw [le_sub_comm,div_le_iff₀ hp']
  linarith only [h.srange.1,h.d.hm hh,mul_le_mul_of_nonneg_right hd hp.le,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (hz.trans hd))]

theorem Live.update (h : Live B p) (he : 1 ≤ 2*B.e) (hs : 1 < B.s)
    (hm : p.m ≤ M) : ∃ U : ℚ, B.iterate (none,M) = .yield (none,U) ∧ p.m ≤ U := by
  obtain ⟨hp,hz⟩ := h.zeta_bound he hs hm
  have hb := (h.gap he).1
  have h₀ := (h.d.d0 (by linarith : 0 < p.e)).1
  have hz' : 0 ≤ B.zeta M := Rat.cast_nonneg.mp (h₀.trans hz)
  rw [Box.iterate]
  dsimp only
  rw [ite_eq_right hp.not_ge,ite_eq_right hz'.not_gt]
  split
  next ht =>
    refine ⟨_,rfl,?_⟩
    have hk : (B.zeta M:ℝ) < 3/4 := by simpa using real_lt ht
    have h₂ := mul_le_mul h.d.top hz h₀ (by norm_num : (0:ℝ) ≤ 4/3)
    have hu := h.d.aux_pre (hb.trans h.d.past.2.1)
    rw [phi_linear (by linarith only [h₂,hk] : p.D*decay (f₀ p) (e₀ p) ≤ 1)] at hu
    push_cast
    refine le_min hm ?_
    have h₃ := mul_le_mul h.d.top (add_le_add (le_refl 1) h₂) (by
      linarith only [mul_nonneg h.d.pos.le h₀]) (by norm_num)
    linarith only [hu,h₃]
  exact ⟨_,rfl,hm⟩

theorem Live.shrink (h : Live B p) (hm : p.m ≤ M) : p.nMag ≤ B.shrinkN M := by
  rw [Box.shrinkN]
  split
  next he =>
    have hh : 1 < 2*(B.e:ℝ) := by simpa using real_lt he
    push_cast
    refine le_min h.n_bound ((le_div_iff₀ (sub_pos.mpr hh)).mpr ?_)
    linarith only [h.d.before.2.1,h.d.Lsum,h.srange.1,hm,mul_le_mul_of_nonneg_right
      h.erange.1 (n0 p)]
  exact h.n_bound

theorem Live.two_passes (h : Live B p) :
    ∃ M : ℚ, p.m ≤ M ∧ B.accept = B.tail M := by
  by_cases he : 1 ≤ 2*B.e ∧ 1 < B.s
  · obtain ⟨M,h₁,hm⟩ := h.update he.1 he.2 h.m_bound
    obtain ⟨N,h₂,hn⟩ := h.update he.1 he.2 hm
    exact ⟨N,hn,accept_loop h.present h.occupied he (loop_done h₁ h₂)⟩
  exact ⟨_,h.m_bound,accept_base h.present h.occupied he⟩

