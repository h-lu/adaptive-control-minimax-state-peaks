module

public import PeakReview.Proofs.CoeffHit

/-! The coefficient-centering witness with the sharp cubic transition. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

namespace Bad

theorem Range.play (h : Range D q) : reaches D (coefficient 2 D) 4 (test D q) := by
  let d := (1/2 : ℝ) • (alt D q - -Loss.line D)
  obtain ⟨hp,hm,ht⟩ := h.final
  have hf : populated (file D q) := by
    intro i
    fin_cases i
    · exact ⟨_,hp⟩
    exact ⟨_,ht⟩
  have hd : d ∈ halfDiff (file D q 0) := ⟨_,hp,_,hm,rfl⟩
  apply (reach_pair (K := coefficient 2 D) (D := D) (i := 0) (d := d)
    (h := [0,first D q,second q,third D q]) rfl hf hd).mono
  change test D q ≤ 1+|d ⬝ᵥ third D q|
  apply le_trans _ (add_le_add_right (le_abs_self _) _)
  rw [h.value]
  apply le_of_eq
  simp [d,Loss.line,alt,third,dotProduct,Fin.sum_univ_two]
  ring

end Bad

theorem coeffAttack : Claim.coeffAttack := by
  intro D hD
  have h : Bad.Range D (min D cap) :=
    ⟨lt_min hD (threshold_gt.trans above),min_le_left _ _,min_le_right _ _⟩
  exact ⟨test_strict,test_cap,h.play⟩

theorem coefficient_exceeds (h : threshold < D) :
    ENNReal.ofReal (P D) < peak D (coefficient 2 D) := by
  obtain ⟨hs,_,A,w,hA,hw,hq⟩ := coeffAttack D (threshold_gt.trans h)
  have ht := (hs h).trans_le hq
  have hp := P_pos (threshold_pos.trans h).le
  exact ((ENNReal.ofReal_lt_ofReal_iff (hp.trans ht)).mpr ht).trans_le (state_le_allCost hA hw 4)

