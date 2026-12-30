module

public import PeakReview.Proofs.Central

/-! Soundness of both support meshes with signed observation centers. -/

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

theorem sign₀ (hv : directRay N P v) (hz : directRay N Q z) (c : ℝ) :
    c*v 0*sign (z 0) = c*|v 0| := by
  rw [abs_of_nonneg hv.2.1,sign,ite_eq_right (not_lt_of_ge hz.2.1),mul_one]

theorem sign₁ (hv : directRay N P v) (hz : directRay N Q z) (c : ℝ) (h : z 1 ≠ 0) :
    c*v 1*sign (z 1) = orient (P.pos == Q.pos) c*|v 1| := by
  have hs : sign (z 1) = orient Q.pos 1 := by
    have h₁ := abs_pos.mpr h
    have h₂ := direct_y hz
    cases he : Q.pos
    · simp only [he,orient,Bool.false_eq_true,↓reduceIte] at h₂ ⊢
      rw [sign,ite_eq_left (by linarith)]
    simp only [he,orient,↓reduceIte] at h₂ ⊢
    rw [sign,ite_eq_right (by linarith)]
  rw [hs]
  conv => lhs;rw [direct_y hv]
  cases P.pos <;> cases Q.pos <;> simp [orient]

theorem measuredCuts : Claim.measuredCuts := by
  intro fine N P Q v z det C c A B E hn hv hz hc ha hb he d ht a b e hbox hs
  have hd : 0 < d := by dsimp only [d];split <;> first | exact hn | exact zero_lt_one
  refine ⟨?_,central hn hd hv.1 hz.1 he ha hb ht⟩
  have ha₀ := div_nonneg (nonneg ha) (num hn).le
  have hb₀ := div_nonneg (nonneg hb) (num hn).le
  have he₀ := div_nonneg (nonneg he) (num hn).le
  let M := a*|v 0|+b*|v 1|
  let L := axisSupport v z c e b M 0
  let R := axisSupport v z c e a L 1
  let init := rect N A B P
  let base := if fine then -init.hi else -50*N
  have h₀ : holdsI N init M := rect_bounds hn hv.1 ha hb
  obtain ⟨f,hf,hval⟩ := (Slab.slab v z c a b e ha₀ hb₀ he₀ hs).1
  have hr : -M ≤ R := (abs_le.mp (Slab.box_bound hf.1 hf.2.1 v)).1.trans hval.le
  have hbase : (base:ℝ) ≤ N*R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (num hn).le)
    unfold base
    rw [mul_neg]
    split
    · rw [Int.cast_neg];exact neg_le_neg h₀.2
    next hh =>
      rw [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,neg_mul,mul_comm (50:ℝ)]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hbox (Bool.eq_false_iff.mpr hh)) (num hn).le)
  have hbase₀ : (base:ℝ) ≤ N*L :=
    hbase.trans (mul_le_mul_of_nonneg_left (Slab.axis_down ..) (num hn).le)
  have hl := axis (fine := fine) (i := 0) hn hd hv.1.2.1 hz.1.2.1 hc hb ht
    (fun _ => sign₀ hv hz c) h₀ hbase₀
  have hr' := axis (fine := fine) (i := 1) hn hd hv.1.2.2 hz.1.2.2
    (signed hc (P.pos == Q.pos)) ha ht (sign₁ hv hz c) hl hbase
  rw [Slab.support_eq ha₀ hb₀ he₀ hs]
  constructor
  · simp only [measuredI,Int.cast_max]
    exact max_le hbase hr'.1
  have keep (k b : ℤ) : (k:ℝ) ≤ ((if fine then k else max b k : ℤ):ℝ) := by
    split
    · exact le_rfl
    rw [Int.cast_max];exact le_max_right ..
  exact hr'.2.trans (keep _ base)

