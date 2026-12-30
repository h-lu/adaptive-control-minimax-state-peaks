module

public import PeakReview.Proofs.Slopes

/-! Entry of actual trajectories into the two rational subdivisions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

theorem P_mono (ha : 0 ≤ a) (hab : a ≤ b) : P a ≤ P b := by
  unfold P;nlinarith

theorem Data.caps (h : Data p) (ht : p.D ≤ D) :
    p.s ≤ P D ∧ p.v ≤ P D ∧ p.m ≤ D*P D ∧ p.nMag ≤ D*P D := by
  have hc (l) (hl : l ≤ p.t+1) (i) : |p.x l i| ≤ P D :=
    (abs_coord _ _).trans ((h.prefix.norm hl).trans (P_mono h.pos.le ht))
  have hb (i) : |p.D*p.pre i| ≤ D*P D := by
    rw [abs_mul,abs_of_pos h.pos]
    exact mul_le_mul ht (hc (p.t-1) (by omega) i) (abs_nonneg _) (h.pos.le.trans ht)
  exact ⟨hc p.t (by omega) _,hc p.t (by omega) _,hb _,hb _⟩

theorem Fall.goal (h : Fall p q) :
    p.excess ≤ p.a*(p.W q-((2+2*q)/p.a-q)) := by
  have hn := mul_nonneg (show 0 ≤ 2-p.a-p.b by linarith [h.d.a1,h.d.b1])
    (sub_nonneg.mpr h.below)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.apos.ne']
  linarith only [h.excess,hn]

theorem Fall.violation (h : Fall p q) (he : 0 < p.excess) :
    (2+2*q)/p.a-q < p.W q := by
  exact sub_pos.mp (pos_of_mul_pos_right (he.trans_le h.goal) h.apos.le)

theorem Fall.required (h : Fall p q) (he : 0 < p.excess) (ht : p.D ≤ D)
    (ha : a*(2+2*D+q) ≤ 2+2*q) : a ≤ p.a := by
  have hu := (h.violation he).trans_le (h.safe.trans h.d.safe)
  have hb := (div_lt_iff₀ h.apos).mp (sub_lt_iff_lt_add.mp hu)
  apply le_of_mul_le_mul_right _ (show 0 < 2+2*D+q by linarith [h.d.pos,h.pos])
  linarith only [ha,hb,mul_le_mul_of_nonneg_left ht h.apos.le]

theorem highEntry : Claim.highEntry := by
  intro p hp _ i
  have h := data hp
  obtain ⟨hs,hv,_⟩ := h.caps h.top
  norm_num [P] at hs hv
  fin_cases i <;> norm_num [highRoot,highPoint]
  · exact h.f01
  · exact h.e01
  · exact ⟨s0 p,hs⟩
  · exact ⟨v0 p,hv⟩

theorem bounded {ext : Bool} (h : lowCase ext p) :
    p.D ≤ ((lowParams ext).1 : ℝ) ∧ Fall p (lowParams ext).2.1 ∧
    ((lowParams ext).2.2 : ℝ)*(2+2*((lowParams ext).1 : ℝ)+(lowParams ext).2.1)
      ≤ 2+2*((lowParams ext).2.1 : ℝ) := by
  have hd := data h.1
  cases ext
  · have ht : p.D ≤ threshold := le_of_not_gt (fun h' => Bool.false_ne_true (h.2.2.mpr h'))
    have hb := ht.trans bracket.2.1.le
    norm_num [lowParams]
    exact ⟨hb,hd,h.2.1,by norm_num,(le_div_iff₀ hd.pos).mpr (by linarith)⟩
  norm_num [lowParams]
  exact ⟨hd.top,hd,h.2.1,by norm_num,hd.quarter⟩

theorem lowEntry : Claim.lowEntry := by
  intro ext p hp he i
  obtain ⟨ht,hf,ha⟩ := bounded hp
  have hl := hf.required he ht ha
  have hu := hf.d.a1
  obtain ⟨hs,hv,hm,hn⟩ := hf.d.caps ht
  cases ext <;> norm_num [P,lowParams] at hs hv hm hn hl <;>
    fin_cases i <;> norm_num [lowRoot,lowParams,lowPoint] <;>
      first | exact ⟨m0 p,hm⟩ | exact ⟨n0 p,hn⟩ | exact ⟨s0 p,hs⟩ | exact ⟨v0 p,hv⟩ | exact ⟨hl,hu⟩

