module

public import PeakReview.Proofs.BalancedOrder

/-! All four large entries and the all-ones state. -/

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

theorem equal_force (hq : 0 < q) (ha : 1 ≤ a) :
    force q (target q) 3 q (prior 4 1) ![a,a,a,a] := by
  intro u
  apply permuted (T := 1) hq _ u
  · intro e
    have he : total (![a,a,a,a] ∘ e) = a+a+a+a := by
      simp only [total,Function.comp_apply,Equiv.sum_comp e (![a,a,a,a] : Vec 4)]
      rw [Fin.sum_univ_four];rfl
    refine ⟨1,1,zero_lt_one,zero_lt_one,fun _ => ⟨le_rfl,le_rfl⟩,fun _ _ => le_rfl,
      ⟨a,?_⟩,?_⟩
    · ext i
      simp only [Pi.mul_apply,Function.comp_apply,Pi.one_apply,one_mul,Pi.smul_apply,smul_eq_mul,mul_one]
      generalize e i = j
      fin_cases j <;> rfl
    rw [he,target]
    change _ ≤ 1^2*(4*(1*(a+a+a+a+q))+2*(q*q))+q*q*q*(2*1)
    linarith [mul_pos hq hq,mul_pos (mul_pos hq hq) hq]
  norm_num [total,Fin.sum_univ_four]
  linarith

theorem slack {ρ k S : ℝ} (hq : 0 < q) (hs : 12 ≤ S)
    (hρ : 9/25 ≤ ρ^2) (hk : 9/25 ≤ ρ^2*k) :
    target q ≤ ρ^2*(4*(k*(S+q))+2*(q*q)) + q*q*q*(2*(3/5)) := by
  have h₁ := mul_le_mul hk (show 12+q ≤ S+q by linarith) (by positivity) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hρ (mul_pos hq hq).le
  have h₃ := mul_nonneg hq.le (show 0 ≤ 11-7*q+5*q^2 by nlinarith [sq_nonneg (10*q-7)])
  unfold target
  linarith

theorem distinct_force (hq : 0 < q) (ha : 3 < a) (hb : a < b) (hb' : b < a+2) :
    force q (target q) 3 q (prior 4 1) ![b,a,a,a] := by
  let s : Vec 4 := ![b,a,a,a]
  let T : Vec 4 := ![a/b,1,1,1]
  have bp : 0 < b := by linarith
  have hT (i : Fin 4) : 3/5 ≤ T i ∧ T i ≤ 1 := by
    have he : 3/5 ≤ a/b := (le_div_iff₀ bp).mpr (by linarith)
    have hu : a/b ≤ 1 := (div_le_one bp).mpr hb.le
    fin_cases i <;> norm_num [T,he,hu]
  have h1 (i : Fin 4) (hi : i ≠ 0) : T i = 1 := by fin_cases i <;> first | rfl | contradiction
  have hs : 12 ≤ total s := by norm_num [total,s,Fin.sum_univ_four];linarith
  intro u
  apply permuted (s := s) (T := T) hq (by linarith) u
  intro e
  let ρ : ℝ := if e 0=0 then 1 else 3/5
  refine ⟨ρ,3/5,by unfold ρ;split <;> norm_num,by norm_num,fun i => hT (e i),?_ ,⟨a,?_⟩,?_⟩
  · intro i hi
    unfold ρ
    split
    · rename_i h
      exact (h1 _ (show e i ≠ 0 by rw [←h];exact e.injective.ne hi)).symm.le
    exact (hT _).1
  · ext i
    simp only [Pi.mul_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    have he (j : Fin 4) : T j * s j = a := by
      fin_cases j <;> norm_num [s,T,div_mul_cancel₀ _ bp.ne']
    exact he _
  apply slack hq
  · simp only [total,Function.comp_apply,Equiv.sum_comp e s]
    exact hs
  · unfold ρ;split <;> norm_num
  simp only [Function.comp_apply,ρ]
  split
  · linarith [(hT (e 0)).1]
  rename_i h
  rw [h1 _ h]
  norm_num

