module

public import PeakReview.Proofs.SquareFinish

/-! Choosing the two responses in order of absolute projected command. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

variable {X Y Q : Vec 4} {A C : ℝ}

structure Slots (k i l m : Fin 4) : Prop where
  ik : i ≠ k
  lk : l ≠ k
  m_ne_k : m ≠ k
  il : i ≠ l
  im : i ≠ m
  lm : l ≠ m

theorem Slots.flip (h : Slots k i l m) : Slots k i m l :=
  ⟨h.ik,h.m_ne_k,h.lk,h.im,h.il,h.lm.symm⟩

theorem ordered_square (hq : 0 < q) (h : Slots k i l m)
    (hs : Supply s z X Y (q*q) A C)
    (hC : 0 < C) (hA : C ≤ A)
    (hx : X l = 1 ∧ X m = 0) (hy : Y l = 0 ∧ Y m = 1)
    (he : 16+q+q*q ≤ A+C ∨ A = C ∧ 16+q+q*q ≤ 4*C)
    (ho : |Y ⬝ᵥ u| ≤ |X ⬝ᵥ u|) :
    reply q (target q) 1 (q*q) (deck s k) z u := by
  let a := outwardUnit (X ⬝ᵥ u) * A
  let b := outwardUnit (Y ⬝ᵥ u) * C
  let w := a • axis l + b • axis m
  have hw (j : Fin 4) : w j = (if j = l then a else 0) + (if j = m then b else 0) := by
    simp [w,axis]
  have hw₀ (j : Fin 4) (hj : j ≠ l) (hj' : j ≠ m) : w j = 0 := by simp [hw,hj,hj']
  have hA' := hC.trans_le hA
  have hwl : |w l| = A := by simp [hw,h.lm,a,abs_mul,abs_of_pos hA']
  have hwm : |w m| = C := by simp [hw,h.lm.symm,b,abs_mul,abs_of_pos hC]
  have hw' : w ∈ box 4 A := by
    intro j
    by_cases hj : j=l
    · rw [hj,hwl]
    by_cases hj' : j=m
    · rwa [hj',hwm]
    rw [hw₀ _ hj hj',abs_zero];exact hA'.le
  have hvx : |X ⬝ᵥ (u+w)| = |X ⬝ᵥ u| + A := by
    rw [dotProduct_add,show X ⬝ᵥ w = a by simp [w,dotProduct_add,dotProduct_smul,dot_axis,hx],
      outward_add _ hA'.le]
  have hvy : |Y ⬝ᵥ (u+w)| = |Y ⬝ᵥ u| + C := by
    rw [dotProduct_add,show Y ⬝ᵥ w = b by simp [w,dotProduct_add,dotProduct_smul,dot_axis,hy],
      outward_add _ hC.le]
  apply respond w
  apply square_last hq (supply_pop hs (by positivity) hw' (hw₀ k h.lk.symm h.m_ne_k.symm))
    h.il h.im h.lm (supply_keep hs h.ik (by rw [hw₀ _ h.il h.im,abs_zero];exact hC.le))
    (supply_keep hs h.m_ne_k hwm.le) hx hy
  · rw [hvx,hvy];exact add_le_add ho hA
  · rw [hvx];positivity
  rw [hvx,hvy]
  rcases he with he|⟨he,h'⟩
  · exact .inl (by linarith [abs_nonneg (X ⬝ᵥ u),abs_nonneg (Y ⬝ᵥ u)])
  exact .inr ⟨supply_keep hs h.lk (hwl.trans he).le,by linarith [abs_nonneg (Y ⬝ᵥ u)]⟩

theorem choose_square (hq : 0 < q) (h : Slots k i l m)
    (hs : Supply s z X Y (q*q) A C)
    (hC : 0 < C) (hA : C ≤ A)
    (hx : X l = 1 ∧ X m = 0) (hy : Y l = 0 ∧ Y m = 1)
    (he : 16+q+q*q ≤ A+C ∨ 16+q+q*q ≤ 4*C) :
    middle q s z k := by
  suffices step : ∀ a, C ≤ a → Supply s z X Y (q*q) a C →
      (16+q+q*q ≤ a+C ∨ a=C ∧ 16+q+q*q ≤ 4*C) → middle q s z k by
    rcases he with he|he
    · exact step A hA hs (.inl he)
    exact step C le_rfl ⟨fun w hw => hs.take w (hw.trans hA),hs.keep⟩ (.inr ⟨rfl,he⟩)
  intro a ha hs' he' u
  rcases le_total |Y ⬝ᵥ u| |X ⬝ᵥ u| with ho|ho
  · exact ordered_square hq h hs' hC ha hx hy he' ho
  exact ordered_square hq h.flip hs'.flip hC ha ⟨hy.2,hy.1⟩ ⟨hx.2,hx.1⟩ he' ho

theorem square (hq : 0 < q) (h : Slots k i l m)
    (hp : plate s Q X Y) (hK : |Q ⬝ᵥ z| = A) (hJ : |X ⬝ᵥ z|+|Y ⬝ᵥ z| = C)
    (hx : X l = 1 ∧ X m = 0) (hy : Y l = 0 ∧ Y m = 1) (hQ : Q l = 0 ∧ Q m = 0)
    (he : 16+q ≤ 2*A ∨ 4+q ≤ A-C)
    (ht : C < A ∨ 0 < B s z ∧ touches s z k) :
    middle q s z k := by
  have hc : 0 ≤ C := hJ ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases ha : C < A
  · apply choose_square hq h (hp.supply hK hJ ha (mul_pos hq hq).le)
      (by linarith [mul_pos hq hq]) (by linarith)
    · simp [subtract,hx,hQ]
    · simp [subtract,hy,hQ]
    rcases he with he|he
    · exact .inl (by linarith [mul_pos hq hq])
    exact .inr (by linarith [mul_pos hq hq])
  obtain ⟨hb,ht⟩ := ht.resolve_left ha
  obtain ⟨p,hp,h⟩ := hp.gain z
  apply touches_win hq hb ht hp
  rw [h,hJ,hK]
  exact le_trans (by rcases he with he|he <;> linarith) (le_abs_self _)

