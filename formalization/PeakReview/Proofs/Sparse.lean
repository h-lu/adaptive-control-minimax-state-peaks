module

public import PeakReview.Proofs.Expand

/-! Soundness of the iterated cube substitution, extended to closed faces by continuity. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Sparse

variable {x : Vec n} {p q : SP n} {i j : Fin n} {e : Expn n} {a b : TermZ n}

theorem open_check (l : List (Fin n)) (hl : l.Nodup)
    (hc : (l.foldl SP.bernsteinStep p).nonneg = true)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i ∈ l, x i < 1) : 0 ≤ p.value x := by
  induction l generalizing x p with
  | nil => exact nonneg hc hx
  | cons j l ih =>
    let y := Function.update x j (x j/(1-x j))
    have hj := hu j (List.mem_cons_self ..)
    have hp := sub_pos.mpr hj
    have hy (i) : 0 ≤ y i := by
      by_cases h : i=j
      · simpa only [h,y,Function.update_self] using div_nonneg (hx j) hp.le
      simpa only [y,Function.update_of_ne h] using hx i
    have hu' (i) (hi : i ∈ l) : y i < 1 := by
      have h : i ≠ j := fun he => (List.nodup_cons.mp hl).1 (he ▸ hi)
      simpa only [y,Function.update_of_ne h] using hu i (List.mem_cons_of_mem j hi)
    have ht := ih (List.nodup_cons.mp hl).2 (p := p.bernsteinStep j) hc hy hu'
    have hs : 0 < y j+1 := by linarith [hy j]
    have he : Function.update y j (y j/(y j+1)) = x := by
      ext i
      by_cases h : i=j
      · subst i
        rw [Function.update_self,div_eq_iff hs.ne']
        rw [show y j = x j/(1-x j) from Function.update_self ..]
        field_simp;ring
      rw [Function.update_of_ne h]
      exact Function.update_of_ne h _ _
    rw [step _ _ hs.ne',he] at ht
    exact nonneg_of_mul_nonneg_left ht (pow_pos hs _)

theorem continuous_value (p : SP n) : Continuous p.value := by
  suffices ∀ l : List (TermZ n), Continuous fun x : Vec n => (l.map (eval (power x))).sum from
    this p.terms
  intro l
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Continuous.add _ ih
    simp only [eval,power]
    fun_prop

theorem cube (hc : p.cubeCheck = true) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : 0 ≤ p.value x := by
  have ht : Tendsto (fun t : ℝ => p.value (t • x)) (𝓝[<] 1) (𝓝 (p.value x)) := by
    have hv : Continuous fun t : ℝ => p.value (t • x) :=
      (continuous_value p).comp (continuous_id.smul continuous_const)
    simpa only [one_smul] using
      (hv.continuousWithinAt (x := (1:ℝ)) (s := Set.Iio 1)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht h₀
  change t < 1 at ht
  change 0 < t at h₀
  refine open_check (List.finRange n) (List.nodup_finRange _) hc
    (fun i => mul_nonneg h₀.le (hx i).1) ?_
  intro i _
  exact lt_of_le_of_lt (mul_le_of_le_one_right h₀.le (hx i).2) ht

theorem sparse : Claim.sparse := by
  intro d p q x
  exact ⟨add p q x,sub p q x,mul p q x,fun i => coord i x,fun k => byInt k p x,
    fun s f => linear s f x,fun h => nonneg h,fun h => cube h⟩

