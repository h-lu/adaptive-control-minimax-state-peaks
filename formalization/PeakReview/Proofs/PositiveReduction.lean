module

public import PeakReview.Proofs.LongKeys

/-! A delayed scalar failure reaches a strictly negative value in the appropriate finite family. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plus

open Scalar Scalar.Pair

variable {d : Pair} {l a b r w y z : ℝ} {k : PlusKey}

def Bad (short : Bool) := ∃ (k : PlusKey) (x : Vec 4), k.used = true ∧ k.short = short ∧
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (positiveForm k).value x < 0

theorem point_mem (H : d.Concern l) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, point x d.b (diag d) (frac d) i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  fin_cases i
  · exact hx
  · exact ⟨H.b,H.toGood.b₁⟩
  · exact diag_mem H
  exact frac_mem H

theorem code_bound (H : d.Concern l) {short : Bool} (hn : ¬Bad short) (hc : coded d short r w)
    (hr : -1 ≤ r) (hr' : r ≤ 1) : (actual d).atR r w ≤ 2 := by
  by_contra! h
  obtain ⟨e,m,he⟩ := corner_bad H hr hr' h
  obtain ⟨br,j,x,t,C⟩ := hc
  apply hn
  refine ⟨⟨short,br,e,m,j⟩,_,?_,rfl,point_mem H C.x01,?_⟩
  · simp only [PlusKey.used,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,or_assoc]
    exact C.used
  rw [C.read H]
  exact mul_neg_of_pos_of_neg (pow_pos C.pos _) (sub_neg.mpr he)

theorem bad_of_concern (H : d.Concern l) {short : Bool} (hs : short = true ↔ d.M ≤ 2) :
    Bad short := by
  have hc : Ready d short := by cases short;exact long_keys H;exact short_keys H
  by_contra hn
  exact checked_cases H hs (code_bound H hn hc.left le_rfl (by norm_num))
    (code_bound H hn hc.middle (by norm_num) zero_le_one)
    (code_bound H hn hc.right (by linarith [H.a]) H.toGood.a₁)
    (code_bound H hn hc.split (cut_range H _).1 (cut_range H _).2)

theorem positiveReduction : Claim.positiveReduction := by
  intro B D h hc h₀ hf
  obtain ⟨d,l,hm,H⟩ := (ordered_issue h hc h₀ hf).orient
  rw [ordered_M] at hm
  have he : decide (‖B.z‖ ≤ 2) = true ↔ d.M ≤ 2 := by rw [hm,decide_eq_true_eq]
  obtain ⟨k,x,hk,hs,hx,hn⟩ := bad_of_concern H he
  exact ⟨k,x,hk,by rw [hs,decide_eq_true_eq],hx,hn⟩

theorem of_table (h : Claim.positiveTable) {B : Probe} {D : ℝ} (hB : B.exitData D)
    (hc : 1 ≤ ‖B.z‖ → B.aim (clip (B.x (dominant B.z)/B.z (dominant B.z)))) :
    B.aim (gain B.z B.x) := by
  by_contra hf
  obtain ⟨k,x,hk,_,hx,hn⟩ := positiveReduction B D hB hc (zero_gain hB.1) hf
  exact hn.not_ge (Sparse.cube (h k hk) hx)

