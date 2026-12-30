module

public import PeakReview.Proofs.Seed

/-! Iteration in Section 6.1 and completion of a single physical play. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Attack
variable {D : ℝ} {K : Policy n} {t : ℕ}

theorem step (hD : 0 ≤ D) (ht : 1 ≤ t) (hn : t+1 < n)
    (h : Stage K D t) : Stage K D (t+1) := by
  obtain ⟨A,w,e,s,ha,hw,he,hes,hfree,hb,hm,hp⟩ := h
  let x := state K A w 0
  have hpos : 0 < largest x (t+1) := hm.trans_le (minor_le _ _)
  obtain ⟨v,hv,ho,hval⟩ := normalized x (by omega) hb hpos
  have hz : ∀ j < t+1, v ⬝ᵥ x j = 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h|h
    · simp [h,x]
    exact ho j h (by omega)
  have hval' : 0 ≤ v ⬝ᵥ x (t+1) := by rw [hval]; exact div_nonneg hpos.le hb.le
  obtain ⟨k,hk⟩ := outside (r := s) hn
  let r : Fin (t+1+1) → Fin n := Fin.cons k s
  let c := gradient x r
  obtain ⟨B,w',hB,hw',hs,hkeep,hnew⟩ :=
    assign (K := K) (k := k) hD ha hw (hfree k (by rintro ⟨j,hj⟩; exact hk j hj)) v c hv hz hval'
  let y := state K B w' 0
  obtain ⟨l,hl⟩ := hes
  refine ⟨B,w',e,r,hB,hw',(hkeep e (hl ▸ hk l)).trans he,⟨l.succ,by simp [r,hl]⟩,?_,?_⟩
  · intro i hi
    rw [hkeep i (fun h => hi ⟨0,by simp [r,h]⟩)]
    apply hfree
    rintro ⟨j,hj⟩
    exact hi ⟨j.succ,by simp [r,hj]⟩
  have hg := grow_det (x := x) (x' := y) (D := D) s k hk hs v hnew
  have hc : |minor x s| ≤ ∑ j, |c j| := by
    have hk' := one_coord c k
    rwa [show c k = minor x s from grad_new x s k hk] at hk'
  have hmx : largest y (t+1) = largest x (t+1) := largest_congr hs
  change 0 < largest y (t+1) ∧ 0 < |minor y r| ∧ largest y (t+1) * rate n D (t+1) ≤ _
  rw [hmx]
  refine ⟨hpos,lt_of_lt_of_le ?_ hg,le_trans ?_ hg⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hval') (hm.trans_le hc)
  · have he : rate n D (t+1) = rate n D t * D := by
      unfold rate
      rw [show t+1-1 = t-1+1 by omega, pow_succ]
      ring
    apply le_trans _ (le_add_of_nonneg_right ((abs_nonneg _).trans hc))
    rw [he,hval]
    calc
      _ = largest x t * rate n D t * D * (largest x (t+1) / largest x t) := by
        have ht' : largest x t ≠ 0 := hb.ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hD)
        (div_nonneg hpos.le hb.le)

theorem stages (hn : 2 ≤ n) (hD : 0 ≤ D) (K : Policy n)
    (ht : 1 ≤ t) (h : t+1 ≤ n) : Stage K D t := by
  induction t,ht using Nat.le_induction with
  | base => exact seed hn hD K
  | succ t ht ih => exact step hD ht h (ih (by omega))

theorem finish {m : ℕ} (hm : 1 ≤ m) (hD : 0 ≤ D) (K : Policy (m+1)) :
    ∃ (A : Plant (m+1)) (w : Noise (m+1)), fits (prior (m+1) D) A ∧ legal w ∧
      1 + (m+1 : ℕ) * D^(m+1) + lowerExtra D * D^m ≤ ‖state K A w 0 (m+1+1)‖ := by
  obtain ⟨A,w,e,s,ha,hw,he,_,_,hb,hs,hp⟩ := stages (by omega) hD K hm le_rfl
  let x := state K A w 0
  have hpos : 0 < largest x (m+1) := hs.trans_le (minor_le _ _)
  obtain ⟨v,hv,ho,hval⟩ := normalized x (by omega) hb hpos
  have hz : ∀ j < m+1, v ⬝ᵥ x j = 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h|h
    · simp [x,h]
    exact ho _ h (by omega)
  have hval' : 0 ≤ v ⬝ᵥ x (m+1) := by rw [hval]; exact div_nonneg hpos.le hb.le
  obtain ⟨B,w',hB,hw',_,_,hnew⟩ :=
    assign (K := K) hD ha hw he v (axis e) hv hz hval'
  refine ⟨B,w',hB,hw',?_⟩
  have haxis (z : Vec (m+1)) : axis e ⬝ᵥ z = z e := by rw [dotProduct_comm,dot_axis]
  rw [haxis,show axis e e = 1 by simp [axis],abs_one,one_mul] at hnew
  have hsum : 1 ≤ ∑ j, |axis e j| := by simpa [axis] using one_coord (axis e) e
  have hl : rate (m+1) D m ≤ v ⬝ᵥ x (m+1) := by
    rw [hval,le_div_iff₀ hb,mul_comm]
    exact hp.trans (minor_le _ _)
  apply le_trans _ (hnew.trans (abs_coord _ _))
  calc
    _ = D * rate (m+1) D m + 1 := by
      unfold rate
      rw [pow_succ,show D^m = D^(m-1)*D by rw [←pow_succ, Nat.sub_add_cancel hm]]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl hD) hsum

end Attack

theorem cofactors : Claim.cofactors := by
  rintro (_|n) hn D hD K
  · omega
  exact Attack.finish (by omega) hD K

