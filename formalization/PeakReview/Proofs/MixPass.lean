module

public import PeakReview.Proofs.MixMain

/-! The alternate mixed comparison permits either sign of the coefficient. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

theorem axial {F : ℝ} {f : ℤ} (hn : 0 < N)
    (ha : magIn N X a) (hb : magIn N Y b) (hy : Y.hi ≤ N) (hg : magIn N Z s)
    (hz : Z.hi ≤ N) (hf : (N:ℝ)*F ≤ f) (hl₀ : 0 ≤ l) (hl : (l:ℝ) ≤ N*q) (hp : 0 < Y.lo)
    (ht : let c := f-2*Z.lo+roundUp (2*(N-Y.lo)*(Y.lo+Z.hi)) Y.lo
          c*(if 0 ≤ c then X.hi else X.lo) ≤ (N-Y.hi)*(l+2*(N-Z.hi))) :
    a*(F-2*s+2*(1-b)+2*(1-b)*s/b) ≤ (1-b)*(q+2*(1-s)) := by
  let K := f-2*Z.lo+roundUp (2*(N-Y.lo)*(Y.lo+Z.hi)) Y.lo
  have hc : (N:ℝ)*(F-2*s+2*(1-b)+2*(1-b)*s/b) ≤ K := by
    unfold K
    push_cast
    linarith only [hf,hg.2.1,axial_extra hn hb hy hg hp]
  have hc' := prod_high ha hc
  have ht' := hc'.trans (Int.cast_le.mpr ht)
  rw [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sub] at ht'
  have h₀ : (N:ℝ)-Y.hi ≤ N*(1-b) := by linarith only [hb.2.2]
  have h₁ : (l:ℝ)+2*(N-Z.hi) ≤ N*(q+2*(1-s)) := by linarith only [hl,hg.2.2]
  have h₂ := (nonneg hl₀).trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr (Int.cast_le.mpr hz))))
  have h₃ := (sub_nonneg.mpr (Int.cast_le.mpr hy)).trans h₀
  apply le_of_mul_le_mul_left _ (mul_pos (num hn) (num hn))
  linarith only [ht'.trans (mul_le_mul h₀ h₁ h₂ h₃)]

theorem mixAcceptance : Claim.mixAcceptance := by
  intro d p hp A B g f h r q N ha hb ha' hb' hg hg' hf hh hr hq hq' ht
  have H := hp
  obtain ⟨_,_,hq₀,_,hr',hf₀,hh₀,_⟩ := H
  rw [mixPass,Bool.or_eq_true] at ht
  rcases ht with ht|ht
  · exact mix_main mpos ha hb ha' hb' hr' hf₀ hh₀ (by linarith [hq₀.1]) hf hh hr hq'
      (of_decide_eq_true ht)
  split at ht
  · next hl =>
    exact Cuts.mixAxis d p hp
      (pos_of_mul_pos_right ((num hl).trans_le hb.2.1) (num mpos).le)
      (axial mpos ha hb hb' hg hg' hf hq hq' hl (of_decide_eq_true ht))
  contradiction

