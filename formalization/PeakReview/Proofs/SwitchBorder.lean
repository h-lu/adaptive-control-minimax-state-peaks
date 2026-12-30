module

public import PeakReview.Proofs.SplitBorder
public import PeakReview.Proofs.Expansion
public import PeakReview.Proofs.Signs

/-! Two bounds for the same bordered determinant, using the appropriate posterior at each switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Cap

variable {D : ℝ} {M : Plant n} {d : Vec n} {z u : ℕ → Vec n} {k i j : ℕ}

variable {K : Policy n} {A : Plant n} {w : Noise n} {t s : ℕ} {v x : Vec n}

theorem late_border (hD : 0 ≤ D) (ha : fits (prior n D) A) (hw : legal w)
    (ht : t < s) (hs : Split (info D K A w s) d) :
    let x := state K A w 0
    ∃ B, fits (info D K A w s) B ∧
      |(bordered B (x (t+1) - command K A w t - B *ᵥ x t) d (x t)).det| ≤ H (n+1)/2 * D^n := by
  intro x
  obtain ⟨l,m,hm,hp,hn⟩ := split_rows (info_good hD K ha hw s) hs
  let B := A.updateRow l m
  have hf : fits (info D K A w s) B := by
    intro i
    by_cases he : i = l
    · subst i;simpa [B] using hm
    rw [show B i = A i from updateRow_ne he]
    exact fits_path K 0 ha hw s i
  have ho := past_mem K A w 0 ht (Nat.zero_le _)
  rw [List.drop_zero] at ho
  have hh := (pair_iff D (past K (path K A w 0 s)) l m d).mp ⟨hp,hn⟩
  let v := x (t+1)-command K A w t - B *ᵥ x t
  have he : |v l| + |d ⬝ᵥ x t| ≤ 1 := by
    change |(x (t+1)-command K A w t) l - B l ⬝ᵥ x t| + _ ≤ _
    rw [show B l = m from updateRow_self]
    exact hh.2 _ ho
  have hr := abs_pair.mpr he
  refine ⟨B,hf,pair_border (l := l) hD (info_prior hf) (info_residual hf ht) ?_ ?_ hr.2 hr.1⟩
  · rw [show B l = m from updateRow_self];exact hp.1
  rw [show B l = m from updateRow_self];exact hn.1

def small (n : ℕ) := n.factorial / capDelta n
def minorError (n : ℕ) := small n * (n+1).factorial

theorem small_pos (n : ℕ) : 0 < small n := div_pos (fact_pos n) (delta_pos n)
theorem minorError_pos (n : ℕ) : 0 < minorError n := mul_pos (small_pos _) (fact_pos _)

theorem small_zero (hm : fits (prior n 1) M) (hv : ‖v‖ ≤ 1) (hd : ‖d‖ ≤ small n) :
    |(border M v d 0).det| ≤ minorError n := by
  have hh (j : Fin (n+1)) : |border M v d 0 (Fin.last n) j| ≤ small n := by
    cases j using Fin.lastCases with
    | last => simpa using (small_pos n).le
    | cast j => simpa using (abs_coord d j).trans hd
  have hi (i j : Fin (n+1)) (hj : j ≠ Fin.last n) : |border M v d 0 j i| ≤ 1 := by
    cases j using Fin.lastCases with
    | last => contradiction
    | cast j =>
      cases i using Fin.lastCases with
      | last => simpa using (abs_coord v j).trans hv
      | cast i => simpa using hm j i
  have hu := one_column (M := (border M v d 0)ᵀ) (Fin.last n) zero_le_one (small_pos n).le hh hi
  rwa [det_transpose,one_pow,mul_one] at hu

theorem early_border (h : Large n D) (hm : fits (prior n D) M) (hv : ‖v‖ ≤ 1)
    (hd : ‖d‖ ≤ small n) (hx : |d ⬝ᵥ x| ≤ 1) :
    |(bordered M v d x).det| ≤ H (n+1)/2*D^n + minorError n * D^(n-1) := by
  have hp := h.pos
  have hh := scale_border h.n1 hp (scalePlant D M) v d
  rw [show D • scalePlant D M = M from smul_inv_smul₀ hp.ne' M] at hh
  rw [bordered_eq,split_col,hh]
  apply (abs_add_le _ _).trans
  rw [add_comm,abs_mul,abs_neg,abs_mul,abs_of_pos (pow_pos hp _),mul_comm (minorError _)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (small_zero (scaled_plant hp hm) hv hd) (pow_pos hp _).le)
  apply (mul_le_of_le_one_left (abs_nonneg _) hx).trans
  have ht := det_caps M (fun _ => D) (fun _ => hp.le) hm
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  rw [mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [H_double h.n1]) (pow_pos hp _).le)

theorem reflect_eval {F : Rows n} (hf : good D F) (ha : fits F A) (x : Vec n) :
    ∃ B : Plant n, fits F B ∧ A *ᵥ x + predict F x = (1/2:ℝ) • (A *ᵥ x - B *ᵥ x) := by
  have h (i : Fin n) : 2*mid (evals (F i) x) - A i ⬝ᵥ x ∈ evals (F i) x := by
    obtain ⟨hn,hc,hv,_⟩ := hf i
    have ⟨hl,hu⟩ := eval_bounds hc (ha i) x
    apply (eval_interval hn hc hv x).ge
    rw [Set.mem_Icc,mid]
    constructor <;> linarith
  choose b hb he using h
  refine ⟨Matrix.of b,hb,?_⟩
  ext i
  change A i ⬝ᵥ x + -mid (evals (F i) x) = 1/2*(A i ⬝ᵥ x - b i ⬝ᵥ x)
  have he' : b i ⬝ᵥ x = _ := he i
  linarith

