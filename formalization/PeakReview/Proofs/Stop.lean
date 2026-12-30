module

public import PeakReview.Proofs.SwitchAt
public import PeakReview.Proofs.Waiting

/-! Permanent safety after a crossing and the support test, Lemma 7.3. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {x : ℕ → Vec n} {s : ℕ}

theorem factor_pos (n : ℕ) : 0 < factor n := by
  unfold factor
  exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (H_ge _)))
    (zero_lt_one.trans_le (H_ge _))

theorem mag_pos (x : Vec n) : 0 < magnitude x :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem norm_le_mag (x : Vec n) : ‖x‖ ≤ magnitude x := le_max_right _ _

def centersFrom (D : ℝ) (x : ℕ → Vec n) (s : ℕ) := ∀ i, s ≤ i →
    ∃ d : Vec n, ‖d‖ ≤ D ∧ d ⬝ᵥ x i = magnitude (x (i+1)) - 1 ∧
      ∀ j < i, |d ⬝ᵥ x j| ≤ 1

theorem centered_growth (hD : 0 ≤ D) (hc : centersFrom D x s) {i : ℕ} (hi : s ≤ i) :
    magnitude (x (i+1)) ≤ 1 + n*D*magnitude (x i) := by
  obtain ⟨d,hd,he,_⟩ := hc _ hi
  have h : d ⬝ᵥ x i ≤ n*D*magnitude (x i) :=
    (le_abs_self _).trans ((dot_bound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) (norm_le_mag _)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD)))
  linarith

theorem short_stop (hn : 2 ≤ n) (hD : 1 ≤ D) (hbig : 4*(n:ℝ)^(n-1) ≤ D)
    (hc : centersFrom D x s) (hr : ready D x s) (i : ℕ) (h1 : s < i) (h2 : i ≤ s+n) :
    ‖x i‖ ≤ D^n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 2 ≤ n*D := by nlinarith
  have hd := zero_le_one.trans hD
  have hg (j : ℕ) :
      magnitude (x (s+1+j)) + 1 ≤ (n*D)^j * (D/(4*(n:ℝ)^(n-1))+2) := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul,Nat.add_zero]
      obtain ⟨d,hd,he,hp⟩ := hc _ le_rfl
      have hh := (abs_le.mp (hr d hd hp)).2
      linarith
    | succ j ih =>
      have hu := centered_growth hd hc (i := s+1+j) (by omega)
      rw [← Nat.add_assoc, pow_succ',mul_assoc]
      exact le_trans (by linarith : magnitude (x (s+1+j+1)) + 1 ≤
        n * D * (magnitude (x (s+1+j)) + 1))
        (mul_le_mul_of_nonneg_left ih (by linarith))
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 1 ≤ (n:ℝ)^(n-1) := one_le_pow₀ (by linarith)
  let j := i-(s+1)
  apply (norm_le_mag _).trans
  have hh := hg j
  rw [show s+1+j = i by unfold j; omega] at hh
  apply (le_add_of_nonneg_right zero_le_one).trans (hh.trans ?_)
  calc
    _ ≤ (n*D)^(n-1) * (D/(4*(n:ℝ)^(n-1))+2) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
        (show j ≤ n-1 by unfold j; omega)) (by positivity)
    _ = D^(n-1) * (D/4 + 2*(n:ℝ)^(n-1)) := by rw [mul_pow]; field_simp
    _ ≤ D^(n-1) * D := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]

theorem tail_respects (hc : centersFrom D x s) (a : ℕ) (ha : s ≤ a) :
    ∃ d : ℕ → Vec n, respects D d (fun i => x (a+i)) (fun i => magnitude (x (a+i))) ∧
      ∀ j < a, ∀ i, |d i ⬝ᵥ x j| ≤ 1 := by
  choose d hd he hb using fun i : ℕ => hc (a+i) (by omega)
  refine ⟨d,⟨?_,fun _ _ _ => norm_le_mag _,?_⟩,fun j hj i => hb i j (by omega)⟩
  · intro i _
    refine ⟨mag_pos _,hd i,?_⟩
    dsimp only
    rw [he, Nat.add_assoc]
    simp
  exact fun i _ j hj => hb i _ (by omega)

theorem tail_sum {R : ℕ → ℝ} {d : ℕ → Vec n} (hD : 1 ≤ D) (h : respects D d x R) :
    (∑ j ∈ Finset.range n, (block d x R (j+1)).det) ≤ poly n 1 * D^(n-1) := by
  let f := fun k => polyCoeff n k * D^(n-1)
  have hd := zero_le_one.trans hD
  calc
    _ ≤ ∑ j ∈ Finset.range n, f (n-1-j) := by
      apply Finset.sum_le_sum
      intro j hj
      replace hj := Finset.mem_range.mp hj
      apply (le_abs_self _).trans
      apply (window_term hd h (j+1) hj).trans
      dsimp only [f,polyCoeff]
      rw [show n-1-j = n-(j+1) by omega]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) (polyCoeff_nonneg _ _)
    _ = ∑ j ∈ Finset.range n, f j := Finset.sum_range_reflect f _
    _ ≤ _ := by
      rw [poly_as_sum,Finset.sum_range_succ,add_mul,Finset.sum_mul]
      simp only [one_pow,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (polyCoeff_nonneg _ _) (pow_nonneg hd _))

theorem long_stop (hn : 2 ≤ n) (hD : 1 ≤ D) (hbig : 2 * poly n 1 ≤ D)
    (hc : centersFrom D x s) (hcross : ∃ t < s, factor n / D ≤ ‖x t‖)
    (i : ℕ) (hi : s+n < i) : ‖x i‖ ≤ D^n := by
  have hd := zero_lt_one.trans_le hD
  have hn' : 1 ≤ n := by omega
  obtain ⟨t,ht,he⟩ := hcross
  have hp := (div_pos (factor_pos n) hd).trans_le he
  let a := i-(n+1)
  obtain ⟨d,hr,hb⟩ := tail_respects hc a (by unfold a;omega)
  let X := fun j => x (a+j)
  let R := fun j => magnitude (X j)
  have hm : |(block d X R 0).det| ≤ D^n / 4 := by
    apply (window_reduced hd.le hr (x t) (norm_pos_iff.mp hp)
      (fun j _ => hb _ (by unfold a;omega) j)).trans
    rw [div_le_iff₀ hp]
    have hg := mul_le_mul_of_nonneg_left he (show 0 ≤ D^n / 4 by positivity)
    apply le_trans _ hg
    unfold factor
    have hpow : D^(n-1)*D = D^n := by rw [←pow_succ,Nat.sub_add_cancel hn']
    field_simp
    nlinarith only [congrArg (fun r => H (n+1) * H n * r) hpow]
  have hr' : R (n+1) ≤ D^n := by
    rw [window n hn' d X R (fun j hj => (hr.1 j hj).1),Finset.sum_range_succ']
    have hh := tail_sum hD hr
    have hg := mul_le_mul_of_nonneg_right hbig (show 0 ≤ D^(n-1) by positivity)
    rw [←pow_succ',Nat.sub_add_cancel hn'] at hg
    have := (le_abs_self _).trans hm
    change (∑ j ∈ Finset.range n, (block d X R (j+1)).det) ≤ _ at hh
    linarith [pow_nonneg hd.le n]
  dsimp only [R,X] at hr'
  rw [show a+(n+1) = i by unfold a;omega] at hr'
  exact (norm_le_mag _).trans hr'

theorem stop : Claim.stop := by
  intro n hn
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (4*(n:ℝ)^(n-1)),
    eventually_ge_atTop (2 * poly n 1)] with D hD hh hg
  intro K A w ha hw x s ht hr i hi
  let X := state (switchAt D K s) A w 0
  have hc : centersFrom D X s := switch_witness (by omega) (zero_le_one.trans hD) K ha hw
  have he (j) (hj : j ≤ s) : X j = x j := switch_state D K A w hj
  rcases le_or_gt i (s+n) with h|h
  · exact short_stop hn hD hh hc ((ready_congr he).mpr hr) i hi h
  obtain ⟨t,ht,ht'⟩ := ht
  exact long_stop hn hD hg hc ⟨t,ht,by rwa [he t ht.le]⟩ _ h

