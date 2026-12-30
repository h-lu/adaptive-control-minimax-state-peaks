module

public import PeakReview.Proofs.Width

/-! Dimension three at an accessible corner. Two rows range over the same triangle. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Three

variable {q R : ℝ} {u : Vec 3}

theorem swap_rows {F : Rows 3} {z d : Vec 3} {a b c : ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : (fiber (F 0) z a).Nonempty)
    (hb : ∀ i : Fin 3, i ≠ 0 → (fiber (F i) z b).Nonempty)
    (hc : ∀ i : Fin 3, i ≠ 0 → d ∈ halfDiff (fiber (F i) z c))
    (he : R ≤ |(d 1-d 2)*(b-c)|/2 + r * mass d) :
    force q R 1 r F z := by
  have h (i : Fin 3) (hi : i ≠ 0) : (fiber (F i) z c).Nonempty := by
    obtain ⟨p,hp,_⟩ := hc i hi
    exact ⟨p,hp⟩
  apply last_two (d := d) (y := ![a,b,c]) (z := ![a,c,b]) hr
  · refine ⟨?_,2,hc 2 (by decide)⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb 1 (by decide)
    · exact h 2 (by decide)
  · refine ⟨?_,1,hc 1 (by decide)⟩
    intro i
    fin_cases i
    · exact ha
    · exact h 1 (by decide)
    · exact hb 2 (by decide)
  rw [show d ⬝ᵥ (![a,b,c]-![a,c,b]) = (d 1 - d 2)*(b-c) by
    simp [dotProduct,Fin.sum_univ_three];ring]
  exact he

theorem triangle {z : Vec 3} (hq : 0 < q) (hgap : z 2 ≤ z 1)
    (hbig : 4 + 2*q + (z 1 - z 2) ≤ z 0 - z 1) :
    force q (8+4*q+2*(q*q)) 1 (q*q)
      (exactRows (prior 3 1) 1 ![3,-1,-1]) z := by
  let H := z 0-z 1
  let h := z 1-z 2
  have h0 : 0 ≤ h := sub_nonneg.mpr hgap
  have h1 : 0 < H := by unfold H;linarith
  let a := h/(H+h)
  have ha : 0 ≤ a := by unfold a;positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hmul : a*(H+h) = h := div_mul_cancel₀ _ (by positivity)
  have hal : a*H ≤ h := by nlinarith
  let d : Vec 3 := ![-a,1,-(1-a)]
  let p : Vec 3 := ![1,-1,-1]
  let b : Vec 3 := ![-1,1,-1]
  let c : Vec 3 := ![-1+2*a,-1,1-2*a]
  let F := exactRows (prior 3 1) 1 ![3,-1,-1]
  have hF (i : Fin 3) (hi : i ≠ 0) : F i = fiber (box 3 1) 1 (-1) := by
    fin_cases i <;> first | contradiction | rfl
  have hb : b ∈ fiber (box 3 1) 1 (-1) := by
    constructor
    · intro i;fin_cases i <;> norm_num [b]
    norm_num [b,dotProduct,Fin.sum_univ_three]
  have hc : c ∈ fiber (box 3 1) 1 (-1) := by
    constructor
    · intro i;fin_cases i <;> norm_num [c,abs_le] <;> constructor <;> linarith
    simp [c,dotProduct,Fin.sum_univ_three];ring
  have he : c ⬝ᵥ z = b ⬝ᵥ z := by
    simp [c,b,dotProduct,Fin.sum_univ_three]
    unfold H h at hmul
    linear_combination 2 * hmul
  apply swap_rows (d := d) (a := (1 : Vec 3) ⬝ᵥ z) (b := p ⬝ᵥ z) (c := b ⬝ᵥ z)
    (mul_pos hq hq).le
  · exact ⟨_,⟨ones_box 3,by norm_num [dotProduct,Fin.sum_univ_three]⟩,rfl⟩
  · intro i hi
    rw [show exactRows (prior 3 1) 1 ![3,-1,-1] i = _ from hF i hi]
    refine ⟨p,⟨?_,?_⟩,rfl⟩
    · intro j;fin_cases j <;> norm_num [p]
    norm_num [p,dotProduct,Fin.sum_univ_three]
  · intro i hi
    rw [show exactRows (prior 3 1) 1 ![3,-1,-1] i = _ from hF i hi]
    exact ⟨b,⟨hb,rfl⟩,c,⟨hc,he⟩,by ext j;fin_cases j <;> simp [d,b,c] <;> ring⟩
  have hm : mass d = 2 := by
    simp [mass,d,Fin.sum_univ_three,abs_of_nonneg ha,abs_of_nonpos (sub_nonpos.mpr ha')]
    ring
  have he' : (d 1-d 2) * (p ⬝ᵥ z - b ⬝ᵥ z) = (2-a) * (2*H) := by
    simp [d,p,b,H,dotProduct,Fin.sum_univ_three];ring
  rw [hm,he']
  apply le_trans _ (add_le_add (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)) le_rfl)
  change 4+2*q+h ≤ H at hbig
  linarith


theorem ordered (hq : 0 < q) (h12 : u 2 ≤ u 1) (hgap : u 1-u 2 ≤ u 0-u 1) :
    reply q (8+4*q+2*(q*q)) 1 q (prior 3 1) 1 u := by
  let z : Vec 3 := ![u 0+3+q,u 1-1-q,u 2-1-q]
  apply use_response (y := ![3,-1,-1]) (w := ![q,-q,-q]) (z := z)
  · intro i;fin_cases i <;> simp [abs_of_pos hq]
  · ext i;fin_cases i <;> simp [z,sub_eq_add_neg] <;> rfl
  exact triangle hq (by simp [z];linarith) (by simp [z];linarith)

theorem corner (hq : 0 < q) : force q (8+4*q+2*(q*q)) 2 q (prior 3 1) 1 := by
  intro u
  obtain ⟨e,he⟩ := decreasing u
  have h01 : u (e 1) ≤ u (e 0) := he (by decide : (0 : Fin 3) ≤ 1)
  have h12 : u (e 2) ≤ u (e 1) := he (by decide : (1 : Fin 3) ≤ 2)
  rcases le_total (u (e 1)-u (e 2)) (u (e 0)-u (e 1)) with h|h
  · apply reply_perm (x := 1) e (a := 1) abs_one
    rw [show (1 : Vec 3) ∘ e = 1 from rfl]
    exact ordered hq (by simpa using h12) (by simpa using h)
  apply reply_perm (x := 1) (Fin.revPerm.trans e) (a := -1) (by simp)
  rw [show (1 : Vec 3) ∘ (Fin.revPerm.trans e) = 1 from rfl]
  apply ordered hq
  · change -1 * u (e 0) ≤ -1 * u (e 1);linarith
  change -1 * u (e 1) - -1 * u (e 0) ≤ -1 * u (e 2) - -1 * u (e 1)
  linarith

theorem corner_cost {D : ℝ} (hD : 0 < D) (K : Policy 3) (h : ‖K [0]‖ ≤ 2) :
    ENNReal.ofReal (1+8*D^3+4*D^2+2*D) ≤ through D K 4 := by
  have he : demand D⁻¹ (8+4*D⁻¹+2*(D⁻¹*D⁻¹)) 2 (K [0]) :=
    demand_sorted _ fun v _ hv hu =>
      ⟨1,signed_cover v hv (fun i => (hu i).trans h),corner (inv_pos.mpr hD)⟩
  obtain ⟨x,hx,hf⟩ := he
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) (force_cost hD K hx hf)
  norm_num
  field_simp
  ring

