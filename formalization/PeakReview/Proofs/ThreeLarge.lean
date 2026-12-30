module

public import PeakReview.Proofs.ThreeSlack
public import PeakReview.Proofs.OneLarge

/-! A large minor, with an additional translated response when two large entries coincide. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Three

variable {q R : ℝ} {u : Vec 3}

def target (q : ℝ) := min (8+2*q) (9+q) + q*q

theorem by_minor {s : Vec 3} {b : ℝ} (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hp : 0 < s 0)
    (hs0 : s 0 = ‖s‖) (hb : b = 0 ∨ 0 ≤ b ∧ b ≤ (∑ i, s i) - 2*‖s‖)
    (he : min (8+2*q) (9+q) ≤ (∑ i, s i)+q + s 1/s 0*(b+q)) :
    force q (target q) 2 q (prior 3 1) s := by
  intro u
  let a := outwardUnit (s 0*u 1-s 1*u 0)
  have ha : |a| = 1 := outward_abs _
  let v : Vec 3 := fun i => a*u i
  have h : 0 ≤ s 0*v 1-s 1*v 0 := by
    rw [show s 0*v 1-s 1*v 0 = a*(s 0*u 1-s 1*u 0) by unfold v;ring,outward_mul]
    exact abs_nonneg _
  apply reply_perm (x := s) (Equiv.refl _) ha
  let y : Vec 3 := ![-b,∑ i, s i,0]
  let w : Vec 3 := ![-q,q,0]
  let z := v+y+w
  change reply q (target q) 1 q (prior 3 1) s v
  refine use_response (y := y) (w := w) (z := z) ?_ rfl ?_
  · intro i;fin_cases i <;> simp [w,abs_of_pos hq,hq.le]
  have hm : min (8+2*q) (9+q) * s 0 ≤ s 0*z 1-s 1*z 0 := by
    have hl := mul_le_mul_of_nonneg_right he hp.le
    rw [add_mul,mul_right_comm (s 1/s 0),div_mul_cancel₀ _ hp.ne'] at hl
    change _ ≤ s 0*(v 1+(∑ i, s i)+q)-s 1*(v 0+-b+-q)
    linarith
  have hpos : 0 < min (8+2*q) (9+q) := by positivity
  exact grow3 (b := b) hq hs (hp.trans_eq hs0) hb ((mul_pos hpos hp).trans_le hm)
    (add_le_add (by rw [←hs0];exact (le_div_iff₀ hp).mpr hm) le_rfl)

theorem max0 {n : ℕ} [NeZero n] {s : Vec n} (h : ∀ i, |s i| ≤ s 0) : s 0 = ‖s‖ :=
  le_antisymm ((le_abs_self _).trans (abs_coord _ _))
    ((norm_iff ((abs_nonneg _).trans (h 0))).mpr h)

theorem two_force (hq : 0 < q) {a : ℝ} (ha : 3 < a) :
    force q (target q) 2 q (prior 3 1) ![a,a,1] := by
  have ha' : 0 < a := by linarith
  have hn : ![a,a,1] 0 = ‖(![a,a,1] : Vec 3)‖ := by
    apply max0
    intro i
    fin_cases i <;> simp [abs_of_pos ha'];linarith
  refine by_minor (b := 1) hq ?_ ha' hn (.inr ⟨zero_le_one,?_⟩) ?_
  · intro i;fin_cases i <;> simp [ha'.le]
  · rw [←hn,Fin.sum_univ_three];simp;linarith
  rw [Fin.sum_univ_three]
  apply (min_le_left _ _).trans
  change _ ≤ a+a+1+q+a/a*(1+q)
  rw [div_self ha'.ne']
  linarith

theorem wide_force (hq : 0 < q) {s : Vec 3} (hs : ∀ i, 0 ≤ s i) (hp : 0 < s 0)
    (hs0 : ∀ i, s i ≤ s 0) (hsum : 9 ≤ ∑ i, s i) :
    force q (target q) 2 q (prior 3 1) s := by
  apply by_minor (b := 0) hq hs hp (max0 fun i => by rw [abs_of_nonneg (hs i)];exact hs0 i)
    (.inl rfl)
  exact (min_le_right _ _).trans ((add_le_add_left hsum _).trans
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg (hs 1) hp.le) (by linarith))))

