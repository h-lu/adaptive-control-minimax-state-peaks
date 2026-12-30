module

public import PeakReview.Proofs.BalancedMoves

/-! Producing normalized responses in both ranges of the balanced sign gap. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

namespace Balanced

variable {K C P G H X Y t B : ℝ} {d p Z V : Vec 4}

theorem Pair.narrow (h : Pair Z j i b c) (hh : 0 < H) (hk : H ≤ K)
    (hs : Slopes b c B) (ha : |a| = H)
    (hv : |L c V i-(1+c)*a| ≤ |L b V j-(1+b)*a|)
    (hm : (1+B)*H ≤ |L b V j-(1+b)*a|) (ht : R ≤ 4*H) :
    ∃ w ∈ box 4 K, w 0=0 ∧ score Z (V+w) w H R := by
  let J := L b V j-(1+b)*a
  let I := L c V i-(1+c)*a
  let σ := outwardUnit J
  let X := |J|+H
  let Y := σ*I-H
  have he : |σ| = 1 := outward_abs _
  have hs' : σ*σ = 1 := by rw [←sq,←sq_abs,he,one_pow]
  have hp : 0 < X := add_pos_of_nonneg_of_pos (abs_nonneg _) hh
  have hσ : |σ*H| = H := by rw [abs_mul,he,one_mul,abs_of_pos hh]
  have hX : (2+B)*H ≤ X := by change _ ≤ |J| at hm;unfold X;linarith
  have hI : |σ*I| ≤ |J| := by rw [abs_mul,he,one_mul];exact hv
  have hY : -X ≤ Y ∧ Y+2*H ≤ X := by
    rw [abs_le] at hI
    unfold Y X;constructor <;> linarith
  let t := Y/X
  have ht₀ : t*X = Y := div_mul_cancel₀ _ hp.ne'
  have ht₁ : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have step (y u : ℝ) (hy : |y|=H) (hu : |u| ≤ 1)
      (heq : σ*(I+y) = u*X) (hen : enough b c u X H) :
      ∃ w ∈ box 4 K, w 0=0 ∧ score Z (V+w) w H R := by
    let w := move j i a (σ*H) y
    obtain ⟨h0,_,_,_,hj,hi⟩ := h.move_eval V a (σ*H) y
    have hx : σ * L b (V+w) j = X := by
      rw [hj,mul_add,←mul_assoc,hs',one_mul]
      exact congrArg (· + H) (outward_mul J)
    have hv' : L c (V+w) i = u*L b (V+w) j :=
      signed_ratio (by rw [hi];exact heq) he hx
    have habs : |L b (V+w) j| = X := by
      rw [hj]
      exact outward_add J hh.le
    have hw : w ∈ box 4 H := h.move_box ha.le hσ.le hy.le
    refine ⟨w,fun l => (hw l).trans hk,h0,h.score_all (hs.bB.trans hs.B1)
      (hs.cB.trans hs.B1) hw hv' hu ?_ ht⟩
    rwa [habs]
  have hg : 2*H ≤ (1-t)*X := by linarith
  rcases choose_estimate hs hX hh ht₁ hg with h₁|h₂
  · apply step (-(σ*H)) t (by rw [abs_neg,hσ]) _ _ h₁
    · exact abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith),ht₁⟩
    rw [mul_add,mul_neg,←mul_assoc,hs',one_mul,ht₀];rfl
  apply step (σ*H) (t+2*H/X) hσ _ _ h₂
  · have ht' := (div_le_iff₀ hp).mpr hg
    have hlo : -1 ≤ t := (le_div_iff₀ hp).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith [div_pos (show 0 < 2*H by positivity) hp],by linarith⟩
  rw [mul_add,←mul_assoc,hs',one_mul,add_mul,ht₀,div_mul_cancel₀ _ hp.ne']
  unfold Y;ring


theorem Gaps.scores (h : Gaps Z G K C) (V : Vec 4) (hq : 0 < q) :
    ∃ w ∈ box 4 (K+q*q), w 0=0 ∧ score Z (V+w) w (C+q*q) (4*G+2*(q*q)) := by
  let P := Z 0-Z 1
  let A := (Z 1-Z 2)/P
  let B := (Z 1-Z 3)/P
  have hp : 0 < P := h.first
  have ha : 0 ≤ A := div_nonneg (sub_nonneg.mpr h.h) hp.le
  have hb : A ≤ B := div_le_div_of_nonneg_right (by linarith [h.f]) hp.le
  have hb' := ha.trans hb
  have hpair : Pair Z 2 3 A B := by
    refine ⟨.inl ⟨rfl,rfl⟩,ha,hb',?_,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hb),neg_sub,show B-A = (Z 2-Z 3)/P by unfold A B;ring,
      div_le_one hp]
    unfold P;linarith [h.pos,h.low,h.small]
  have hc : 0 < C+q*q := add_pos (h.pos.trans_le h.low) (mul_pos hq hq)
  have hk : C+q*q ≤ K+q*q := add_le_add_left h.le _
  rcases le_or_gt (4*G) (K+C) with he|he
  · have ht : 4*G+2*(q*q) ≤ K+q*q+(C+q*q) := by linarith
    rcases le_total |L B V 3| |L A V 2| with ho|ho
    · exact hpair.wide hc hk ho ht
    exact hpair.flip.wide hc hk ho ht
  have h1 : B ≤ 1 := by
    apply (div_le_one hp).mpr
    unfold P;linarith [h.large,h.small,h.low,h.f]
  have h2 : 2*B ≤ 1+A := by
    unfold A B
    field_simp
    unfold P;linarith [h.large,h.small,h.low]
  let d := -(outwardUnit (L B V 3)*(C+q*q))
  have hd : |d| = C+q*q := by unfold d;rw [abs_neg,abs_mul,outward_abs,one_mul,abs_of_pos hc]
  have hh : (1+B)*(C+q*q) ≤ |L B V 3 - (1+B)*d| := by
    rw [show L B V 3-(1+B)*d = L B V 3+outwardUnit (L B V 3)*((1+B)*(C+q*q))
      by unfold d;ring,outward_add _ (by positivity)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have ht : 4*G+2*(q*q) ≤ 4*(C+q*q) := by linarith [h.low,mul_pos hq hq]
  rcases le_total |L B V 3-(1+B)*d| |L A V 2-(1+A)*d| with ho|ho
  · exact hpair.narrow hc hk ⟨ha,hb',hb,le_rfl,h1,by linarith⟩ hd ho (hh.trans ho) ht
  exact hpair.flip.narrow hc hk ⟨hb',ha,le_rfl,hb,h1,h2⟩ hd ho hh ht

