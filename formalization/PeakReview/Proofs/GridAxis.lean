module

public import PeakReview.Proofs.RatioGrid

/-! Support bounds survive outward rounding, including an omitted vanishing pivot. -/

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

variable {T' : ZI} {fine : Bool} {i : Fin 2} {base : ℤ}

def numL (X C : ZI) (E B d : ℤ) (T : ZI) :=
  let l := C.lo+E
  l*(if 0 ≤ l then X.lo else X.hi)*d+B*T.lo

def numH (X C : ZI) (E B d : ℤ) (T : ZI) :=
  let l := C.hi+E
  l*(if 0 ≤ l then X.hi else X.lo)*d+B*T.hi

theorem num_bounds (hd : 0 < d) (hx : magIn N X s) (hc : holdsI N Z c)
    (hB : 0 ≤ B) (ht : magIn (N*d) T' q) (E : ℤ) :
    let w := (N*c+(E:ℝ))*(N*s)*d+B*(((N*d:ℤ):ℝ)*q)
    (numL X Z E B d T':ℝ) ≤ w ∧ w ≤ (numH X Z E B d T':ℝ) := by
  have h₁ := prod_low hx (l := Z.lo+E)
    (show ((Z.lo+E:ℤ):ℝ) ≤ N*c+(E:ℝ) by rw [Int.cast_add];exact add_le_add_left hc.1 _)
  have h₂ := prod_high hx (u := Z.hi+E)
    (show N*c+(E:ℝ) ≤ ((Z.hi+E:ℤ):ℝ) by rw [Int.cast_add];exact add_le_add_left hc.2 _)
  dsimp only [numL,numH]
  simp only [Int.cast_add,Int.cast_mul] at h₁ h₂ ⊢
  rw [←Int.cast_mul (m := N) (n := d)]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right h₁ (num hd).le)
    (mul_le_mul_of_nonneg_left ht.2.1 (nonneg hB)),
    add_le_add (mul_le_mul_of_nonneg_right h₂ (num hd).le)
    (mul_le_mul_of_nonneg_left ht.2.2 (nonneg hB))⟩

theorem axis (hn : 0 < N) (hd : 0 < d) (hx : magIn N X |v i|) (hy : magIn N Y |z i|)
    (hc : holdsI N Z c) (hB : 0 ≤ B) (ht : magIn (N*d) T' |cross v z|)
    (hs : z i ≠ 0 → a*v i*sign (z i) = c*|v i|)
    (hw : holdsI N U w)
    (hb : (base:ℝ) ≤ N*axisSupport v z a (E/N) (B/N) w i) :
    holdsI N (axisCut fine d base U X Y Z E B T') (axisSupport v z a (E/N) (B/N) w i) := by
  let p := numL X Z E B d T'
  let q := numH X Z E B d T'
  let R := (a*v i*sign (z i) + E/N*|v i| + B/N*|cross v z|)/|z i|
  have he (h : z i ≠ 0) :
      (p:ℝ) ≤ N*R*(d*(N*|z i|)) ∧ (N:ℝ)*R*(d*(N*|z i|)) ≤ q := by
    rw [show (N:ℝ)*R*(d*(N*|z i|)) =
       (N*c+(E:ℝ))*(N*|v i|)*d+B*(((N*d:ℤ):ℝ)*|cross v z|) by
        unfold R;rw [hs h,Int.cast_mul]
        have h₁ := (num hn).ne'
        have h₂ := (abs_pos.mpr h).ne'
        field_simp]
    exact num_bounds hd hx hc hB ht E
  have hn0 (h : 0 < Y.lo) : z i ≠ 0 := by
    exact abs_pos.mp (pos_of_mul_pos_right ((num h).trans_le hy.2.1) (num hn).le)
  unfold axisCut
  dsimp only
  split
  · next hl =>
    have h := hn0 hl
    rw [axisSupport,ite_eq_right h]
    change holdsI N ⟨min U.lo (p/(d*if 0 ≤ p then Y.hi else Y.lo)),
      min U.hi (roundUp q (d*if 0 ≤ q then Y.lo else Y.hi))⟩ (min w R)
    simp only [holdsI,Int.cast_min,mul_min_of_nonneg _ _ (num hn).le]
    exact ⟨min_le_min hw.1 (ratio_low hd hy hl (he h).1),
      min_le_min hw.2 (ratio_high hd hy hl (he h).2)⟩
  split
  · change holdsI N ⟨min U.lo (if p < 0 then base else 0),U.hi⟩ _
    refine ⟨?_,(mul_le_mul_of_nonneg_left (Slab.axis_down ..) (num hn).le).trans hw.2⟩
    simp only [Int.cast_min]
    split
    · exact (min_le_right ..).trans hb
    next hp =>
      rw [axisSupport]
      split
      · exact (min_le_left ..).trans hw.1
      next hz =>
        rw [mul_min_of_nonneg _ _ (num hn).le]
        refine le_min ((min_le_left ..).trans hw.1) ((min_le_right ..).trans ?_)
        rw [Int.cast_zero]
        exact nonneg_of_mul_nonneg_left ((nonneg (le_of_not_gt hp)).trans (he hz).1)
          (mul_pos (num hd) (mul_pos (num hn) (abs_pos.mpr hz)))
  next hnz =>
    have hh : z i = 0 := by
      have h₀ : Y.hi ≤ 0 := le_of_not_gt (fun h => hnz (.inr h))
      exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right
        (hy.2.2.trans (Int.cast_nonpos.mpr h₀)) (num hn))
    rwa [axisSupport,ite_eq_left hh]

