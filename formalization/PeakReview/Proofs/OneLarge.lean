module

public import PeakReview.Proofs.Triangle

/-! One excluded corner coordinate in dimension three. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Three

variable {q R : ℝ} {u : Vec 3}

variable {a : ℝ}

theorem normal_one (ha : 3 < a) (z : Vec 3) (h1 : z 2 < z 1)
    (hm : z 0 / a ≤ (z 1 + z 2)/2) :
    ∃ d ∈ box 3 1, d 2 = 1 ∧ d ⬝ᵥ ![a,1,1] = 0 ∧ d ⬝ᵥ z = 0 := by
  let t := z 0 / a
  have ht : t < z 1 := by unfold t;linarith
  have hpos := sub_pos.mpr ht
  let b := (t-z 2)/(z 1-t)
  have hb : |b| ≤ 1 := by
    rw [abs_div,abs_of_pos hpos,div_le_one hpos,abs_le]
    unfold t
    constructor <;> linarith
  have ha' : 0 < a := by linarith
  refine ⟨![-(1+b)/a,b,1],?_,rfl,?_,?_⟩
  · intro i
    fin_cases i
    · change |-(1+b)/a| ≤ 1
      rw [abs_div,abs_of_pos ha',div_le_one ha',abs_neg,abs_le]
      constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
    · exact hb
    exact abs_one.le
  · simp [dotProduct,Fin.sum_univ_three]
    field_simp
    ring
  have he : b*(z 1-t) = t-z 2 := div_mul_cancel₀ _ hpos.ne'
  simp [dotProduct,Fin.sum_univ_three]
  rw [div_mul_eq_mul_div,←mul_div_assoc']
  change (-b + -1)*t + b*z 1 + z 2 = 0
  linear_combination he

theorem one_next (hq : 0 < q) (ha : 3 < a) (z : Vec 3)
    (h : 8+2*q ≤ z 1-z 2) (hm : z 0/a ≤ (z 1+z 2)/2) :
    force q (8+2*q+q*q) 1 (q*q)
      (exactRows (prior 3 1) ![a,1,1] ![0,a+2,-a]) z := by
  let s : Vec 3 := ![a,1,1]
  let F := exactRows (prior 3 1) s ![0,a+2,-a]
  obtain ⟨d,hd,hd2,ho,hz⟩ := normal_one ha z (by linarith) hm
  have hd' : d ∈ halfDiff (F 0) := symmetric_fiber hd (neg_box hd) ho
  let p : Vec 3 := ![0,1,-1]
  let m : Vec 3 := ![-1,0,0]
  have hp : p ∈ halfDiff (F 2) := by
    apply fiber_pair (p := m)
    · intro i;fin_cases i <;> norm_num [m,p]
    · intro i;fin_cases i <;> norm_num [m,p]
    · change m ⬝ᵥ s = -a
      simp [m,s,dotProduct,Fin.sum_univ_three]
    simp [p,s,dotProduct,Fin.sum_univ_three]
  have hf : populated F := by
    intro i
    fin_cases i
    · obtain ⟨b,hb,_⟩ := hd';exact ⟨b,hb⟩
    · refine ⟨1,ones_box 3,?_⟩
      change (1 : Vec 3) ⬝ᵥ s = a+2
      simp [s,dotProduct,Fin.sum_univ_three];ring
    obtain ⟨b,hb,_⟩ := hp;exact ⟨b,hb⟩
  apply last_one (mul_pos hq hq).le hf hd' hz (by decide) hp
  have hl : 1 ≤ mass d := by simpa [hd2,mass] using Attack.one_coord d 2
  rw [hd2,abs_one,one_mul,show p ⬝ᵥ z = z 1-z 2 by simp [p,dotProduct,Fin.sum_univ_three,sub_eq_add_neg]]
  exact add_le_add (h.trans (le_abs_self _)) (le_mul_of_one_le_right (by positivity) hl)

theorem one_ordered (hq : 0 < q) (ha : 3 < a)
    (hm : u 0/a ≤ (u 1+u 2)/2) (h12 : u 2 ≤ u 1) :
    reply q (8+2*q+q*q) 1 q (prior 3 1) ![a,1,1] u := by
  refine use_response (y := ![0,a+2,-a]) (w := ![0,q,-q]) (z := u + ![0,a+2,-a] + ![0,q,-q]) ?_ rfl ?_
  · intro i;fin_cases i <;> simp [abs_of_pos hq,hq.le]
  apply one_next hq ha
  · change 8+2*q ≤ u 1+(a+2)+q-(u 2+-a+-q);linarith
  change (u 0+0+0)/a ≤ (u 1+(a+2)+q+(u 2+-a+-q))/2
  simp only [add_zero]
  linarith

theorem one_force (hq : 0 < q) (ha : 3 < a) :
    force q (8+2*q+q*q) 2 q (prior 3 1) ![a,1,1] := by
  intro u
  let s := outwardUnit ((u 1+u 2)/2 - u 0/a)
  have hs : |s| = 1 := outward_abs _
  have hm : s*u 0/a ≤ (s*u 1+s*u 2)/2 := by
    have h : 0 ≤ s*((u 1+u 2)/2 - u 0/a) := by rw [outward_mul];exact abs_nonneg _
    rw [mul_sub,←mul_div_assoc,←mul_div_assoc] at h
    linarith
  rcases le_total (s*u 2) (s*u 1) with h|h
  · apply reply_perm (x := ![a,1,1]) (Equiv.refl _) hs
    exact one_ordered hq ha hm h
  let e : Perm 3 := Equiv.swap 1 2
  apply reply_perm (x := ![a,1,1]) e hs
  have he : ![a,1,1] ∘ e = ![a,1,1] := by ext i;fin_cases i <;> rfl
  rw [he]
  apply one_ordered hq ha _ h
  change s*u 0/a ≤ (s*u 2+s*u 1)/2
  rwa [add_comm (s*u 2)]

