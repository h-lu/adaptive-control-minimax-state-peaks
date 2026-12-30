module

public import PeakReview.Proofs.TripleUnequal
public import PeakReview.Proofs.BalancedCase

/-! An attainable first state for each unrestricted first command in dimension four. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

theorem near {d : ℝ} (ha : -1 ≤ a-v 0 ∧ a-v 0 ≤ 1)
    (hb : -1 ≤ b-v 1 ∧ b-v 1 ≤ 1) (hc : -1 ≤ c-v 2 ∧ c-v 2 ≤ 1)
    (hd : -1 ≤ d-v 3 ∧ d-v 3 ≤ 1) : ‖![a,b,c,d]-v‖ ≤ 1 := by
  rw [norm_iff zero_le_one]
  intro i
  rw [Pi.sub_apply,abs_le]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  exact hd

theorem sorted (hq : 0 < q) (hu : Antitone v) (hp : ∀ i, 0 ≤ v i) :
    demand q (target q) 3 v := by
  have h01 : v 1 ≤ v 0 := hu (by decide : (0 : Fin 4) ≤ 1)
  have h12 : v 2 ≤ v 1 := hu (by decide : (1 : Fin 4) ≤ 2)
  have h23 : v 3 ≤ v 2 := hu (by decide : (2 : Fin 4) ≤ 3)
  have hpos := hp 3
  rcases le_or_gt (v 0) 2 with h0|h0
  · refine ⟨![1,1,1,1],?_,Balanced.equal_force hq le_rfl⟩
    apply near <;> constructor <;> linarith
  rcases le_or_gt (v 1) 2 with h1|h1
  · refine ⟨![v 0+1,1,1,1],?_,dom_force hq (by linarith) (.inl rfl) (by linarith)⟩
    apply near <;> constructor <;> linarith
  rcases le_or_gt (v 2) 2 with h2|h2
  · rcases le_or_gt (v 0 - v 1) 2 with h|h
    · refine ⟨![v 1+1,v 1+1,1,1],?_,Twin.equal_force hq (by linarith)⟩
      apply near <;> constructor <;> linarith
    refine ⟨![v 0+1,v 1+1,1,1],?_,dom_force hq (by linarith) (.inr (by linarith)) (by linarith)⟩
    apply near <;> constructor <;> linarith
  rcases le_or_gt (v 3) 2 with h3|h3
  · rcases le_or_gt (v 0 - v 2) 2 with h|h
    · refine ⟨![v 2+1,v 2+1,v 2+1,1],?_,Triple.equal_force hq (by linarith)⟩
      apply near <;> constructor <;> linarith
    refine ⟨![v 0+1,v 1+1,v 2+1,1],?_,?_⟩
    · apply near <;> constructor <;> linarith
    rcases le_or_gt 16 (total ![v 0+1,v 1+1,v 2+1,1]) with ht|ht
    · apply sum_force hq _ ht
      intro i
      fin_cases i <;> norm_num <;> linarith
    apply Triple.skew_force hq
    refine ⟨rfl,?_,?_,?_,?_,ht⟩ <;> norm_num <;> linarith
  rcases le_or_gt 16 (total (v+1)) with ht|ht
  · refine ⟨v+1,?_,sum_force hq ?_ ht⟩
    · rw [add_sub_cancel_left,norm_iff zero_le_one]
      exact ones_box _
    intro i
    rw [Pi.add_apply,Pi.one_apply]
    linarith [hp i]
  rcases le_or_gt (v 0 - v 3) 2 with h|h
  · refine ⟨![v 3+1,v 3+1,v 3+1,v 3+1],?_,Balanced.equal_force hq (by linarith)⟩
    apply near <;> constructor <;> linarith
  simp only [total,Fin.sum_univ_four,Pi.add_apply,Pi.one_apply] at ht
  refine ⟨![v 0-1,v 3+1,v 3+1,v 3+1],?_,Balanced.distinct_force hq (by linarith)
    (by linarith) (by linarith)⟩
  apply near <;> constructor <;> linarith

