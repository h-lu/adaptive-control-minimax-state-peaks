module

public import PeakReview.Proofs.Square

/-! A gap from one free row or a product of gains from two rows of the same square. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

variable {F : Rows 4} {X Y : Vec 4}

theorem product_gain {a b : ℝ} (ha : 0 < a) :
    4*b ≤ (b/a+1)*(a+b) := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

theorem unit_mass {d : Vec 4} (hi : |d i| = 1) : 1 ≤ mass d :=
  hi.ge.trans (Attack.one_coord _ _)

theorem square_last (hq : 0 < q) (hF : populated F)
    (hil : i ≠ l) (him : i ≠ m) (hlm : l ≠ m)
    (hi : contains (halfDiff (F i)) X Y)
    (hm : contains (halfDiff (F m)) X Y)
    (hx : X l = 1 ∧ X m = 0) (hy : Y l = 0 ∧ Y m = 1)
    (hxy : |Y ⬝ᵥ v| ≤ |X ⬝ᵥ v|) (hpos : 0 < |X ⬝ᵥ v|)
    (he : 16+q+q*q ≤ |X ⬝ᵥ v|+|Y ⬝ᵥ v| ∨
      contains (halfDiff (F l)) X Y ∧ 16+q+q*q ≤ 4 * |Y ⬝ᵥ v|) :
    force q (target q) 1 (q*q*q) F v := by
  let d := Y - ((Y ⬝ᵥ v)/(X ⬝ᵥ v)) • X
  obtain ⟨hd,ho⟩ := hi.kill (abs_pos.mp hpos) hxy
  have hdm : |d m| = 1 := by simp [d,hx.2,hy.2]
  have hl : q*q*q ≤ q*q*q * mass d := le_mul_of_one_le_right (by positivity) (unit_mass hdm)
  rcases he with he|⟨hs,he⟩
  · obtain ⟨p,hp,h⟩ := hm.gain v
    apply last_one (by positivity) hF hd ho him hp
    change target q ≤ |d m| * _ + q*q*q * mass d
    rw [hdm,one_mul]
    exact add_le_add (he.trans (h.ge.trans (le_abs_self _))) hl
  let p := outwardUnit (X ⬝ᵥ v) • X + outwardUnit (Y ⬝ᵥ v) • Y
  have hp (S : Set (Vec 4)) (h : contains S X Y) : p ∈ S :=
    h _ _ (outward_abs _).le (outward_abs _).le
  have hp' : |p ⬝ᵥ v| = |X ⬝ᵥ v|+|Y ⬝ᵥ v| := by
    rw [show p = _ + _ from rfl,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,
      smul_eq_mul,outward_mul,outward_mul,abs_of_nonneg (by positivity)]
  apply last_double (by positivity) hF hd ho hil him hlm (hp _ hs) (hp _ hm)
  have hdl : |d l| = |Y ⬝ᵥ v|/|X ⬝ᵥ v| := by simp [d,hx.1,hy.1,abs_div]
  change target q ≤ (|d l|+|d m|)*_ + q*q*q * mass d
  rw [hdl,hdm,hp']
  exact add_le_add (he.trans (product_gain hpos)) hl

theorem supply_pop {w : Vec 4} (h : Supply s z X Y r a b) (hr : 0 ≤ r)
    (hw : w ∈ box 4 a) (hk : w k = 0) : populated (cut (deck s k) z w r) := by
  intro i
  by_cases he : i=k
  · subst i
    exact ⟨0,deck_zero _ _ _,by simpa [hk] using hr⟩
  rw [cut,deck,ite_eq_right he]
  exact h.take _ (hw i)

theorem supply_keep {w : Vec 4} (h : Supply s z X Y r a b) (hi : i ≠ k) (hw : |w i| ≤ b) :
    contains (halfDiff (cut (deck s k) z w r i)) X Y := by
  rw [cut,deck,ite_eq_right hi]
  exact h.keep _ hw

