module

public import PeakReview.Proofs.Sheet

/-! Physical two-row bounds in any common enclosing parallelogram. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Reflect

variable {q v e f : Point} {X Y m l r k α β g h : ℝ}

variable {S T U : Set Point} {M : Plant 2} {w o : Point}

theorem Sheet.second_pair (h : Sheet S T z X) (hb : inside M S o)
    (hq : q ∈ T) (hv : v ∈ T) :
    ∃ q' v', q = o+q' ᵥ* M ∧ v = o+v' ᵥ* M ∧
      Second q' v' (M *ᵥ z) X (mid (evals S z)-o ⬝ᵥ z) := by
  obtain ⟨q',hq',he⟩ := hb _ (h.prior hq)
  obtain ⟨v',hv',hf⟩ := hb _ (h.prior hv)
  refine ⟨q',v',he,hf,hq',hv',?_,?_,h.center hb (h.prior hq) he⟩
  · have ht := h.strip _ hq
    rw [he,add_dotProduct,←dotProduct_mulVec] at ht
    rwa [show X + (mid (evals S z)-o ⬝ᵥ z)-q' ⬝ᵥ M *ᵥ z =
      X+mid (evals S z)-(o ⬝ᵥ z+q' ⬝ᵥ M *ᵥ z) by ring]
  have ht := h.strip _ hv
  rw [hf,add_dotProduct,←dotProduct_mulVec] at ht
  rwa [show X + (mid (evals S z)-o ⬝ᵥ z)-v' ⬝ᵥ M *ᵥ z =
    X+mid (evals S z)-(o ⬝ᵥ z+v' ⬝ᵥ M *ᵥ z) by ring]

def half (p u : Point) := (1/2 : ℝ) • (p-u)

theorem cross_covariant (p d : Point) (M : Plant 2) :
    cross (p ᵥ* M) (d ᵥ* M) = M.det * cross p d := by
  simp [cross,vecMul,dotProduct,Fin.sum_univ_two,det_fin_two];ring

theorem cross_half (p u d : Point) : cross (half p u) d = det p u d := by
  simp [cross,half,det];ring

theorem cross_move (o p u d : Point) (M : Plant 2) :
    cross (half (o+p ᵥ* M) (o+u ᵥ* M)) (d ᵥ* M) = M.det * det p u d := by
  rw [half,add_sub_add_left_eq_sub,←sub_vecMul,←smul_vecMul,cross_covariant,←cross_half];rfl

theorem two_rows {S' T' : Set Point} (h : Sheet S T z X) (h' : Sheet S' T' z Y)
    (hb : inside M S o) (hb' : inside M S' w)
    (hp : p+d ∈ T) (hm : p-d ∈ T) (hu : u ∈ T) (hq : q ∈ T') (hv : v ∈ T') :
    |cross (half q v) d * X - cross (half p u) d * Y| ≤ 3* |M.det| ∧
    |cross (half q v) d * X| ≤ 3* |M.det| := by
  obtain ⟨p',d',u',hep,hed,heu,ht⟩ := h.first_pair hb hp hm hu
  obtain ⟨q',v',heq,hev,ht'⟩ := h'.second_pair hb' hq hv
  rw [hep,hed,heu,heq,hev,cross_move,cross_move,mul_assoc,mul_assoc,←mul_sub,
    abs_mul,abs_mul, mul_comm 3]
  exact ⟨mul_le_mul_of_nonneg_left (first ht ht') (abs_nonneg _),
    mul_le_mul_of_nonneg_left (only_first ht ht') (abs_nonneg _)⟩

