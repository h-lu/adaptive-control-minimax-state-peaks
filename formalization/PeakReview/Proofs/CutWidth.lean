module

public import PeakReview.Proofs.CutPair

/-! Reflection about an interval midpoint and width of the surviving part of the interval. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Cuts

variable {F G : Rows 2} {S T : Set Point} {q e h g m l r w : ℝ} {v f L : Point}

theorem radius_sub (hn : S.Nonempty) (hc : IsCompact S) (ht : IsCompact T) (hs : S ⊆ T)
    (x : Point) : rad (evals S x) ≤ rad (evals T x) := by
  obtain ⟨m,d,hp,hm,he⟩ := (rad_greatest hn hc x).1
  exact (rad_greatest (hn.mono hs) ht x).2 ⟨m,d,hs hp,hs hm,he⟩

theorem mirror (hf : good D F) (hp : p ∈ F i) (x : Point) :
    ∃ f ∈ F i, |dev F i p x| = |(p-f) ⬝ᵥ x|/2 := by
  obtain ⟨hn,hc,hv,_⟩ := hf i
  have he : 2*mid (evals (F i) x)-p ⬝ᵥ x ∈ evals (F i) x := by
    obtain ⟨ha,hb⟩ := eval_bounds hc hp x
    apply (Set.ext_iff.mp (eval_interval hn hc hv x) _).mpr
    rw [Set.mem_Icc,mid];constructor <;> linarith
  obtain ⟨f,hf,he⟩ := he
  change f ⬝ᵥ x = _ at he
  refine ⟨f,hf,?_⟩
  rw [sub_dotProduct,he,dev,show p ⬝ᵥ x - (2*mid (evals (F i) x)-p ⬝ᵥ x) =
    2*(p ⬝ᵥ x-mid (evals (F i) x)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem diff_bound (hx : |a| ≤ R) (hy : |b| ≤ R) (hc : |a-c| ≤ e) (hd : |b-c| ≤ e) :
    |a-b|/2 ≤ min e ((R+e-|c|)/2) := by
  rw [le_min_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),abs_le,abs_le]
  rw [abs_le] at hx hy hc hd
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h];constructor <;> constructor <;> linarith
  rw [abs_of_nonpos h];constructor <;> constructor <;> linarith

theorem two_rows (hf : good D F) (hp : p ∈ centeredCut F x y e i)
    (hu : u ∈ centeredCut F x y e i) (hr : rad (evals (F i) x) ≤ R) :
    |(p-u) ⬝ᵥ x|/2 ≤ min e ((R+e-|y i|)/2) := by
  have ha : |dev F i p x| ≤ R := (mid_bound (hf i).2.1 hp.1 x).trans hr
  have hb : |dev F i u x| ≤ R := (mid_bound (hf i).2.1 hu.1 x).trans hr
  have he := diff_bound ha hb hp.2 hu.2
  rw [sub_dotProduct,←sub_sub_sub_cancel_right _ _ (mid (evals (F i) x))]
  exact he

theorem pair_limit (hf : good D F) (hp : pairIn (centeredCut F x y e i) p d) :
    |y i| ≤ e+rad (evals (F i) x)-2*|d ⬝ᵥ x| := by
  obtain ⟨hh,he⟩ := cut_pair hp
  have ht := abs_sub_le (y i) (dev F i p x) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  linarith only [ht,he,pair_dev hf hh x]

theorem cut_magnitude (hp : p ∈ centeredCut F x y e i) :
    |y i| ≤ e+|dev F i p x| := by
  have ht := abs_sub_le (y i) (dev F i p x) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  exact ht.trans (add_le_add_left hp.2 _)

theorem pair_magnitude (hp : pairIn (centeredCut F x y e i) p d) :
    |y i| ≤ e-|d ⬝ᵥ x|+|dev F i p x| := by
  have ht := abs_sub_le (y i) (dev F i p x) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  linarith only [ht,(cut_pair hp).2]

