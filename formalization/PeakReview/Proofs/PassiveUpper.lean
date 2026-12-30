module

public import PeakReview.Proofs.PhysicalSlope

/-! The sharp linear term and the upper bound for a centered block. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

open Reflect

variable {z p u d q v : Point} {μ ν : ℝ}

variable {x y s : Point} {i : Fin 2} {η D : ℝ} {F : ℕ → Rows 2} {S T : Set Point}

theorem endpoint (h : Sheet S T x Y) (hp : p+d ∈ T) (hm : p-d ∈ T) (hs : |η|=1) :
    ∃ u ∈ S, η*Y ≤ η*(half p u ⬝ᵥ x)+1-3* |d ⬝ᵥ x|/2 := by
  have hb := eval_bounds h.compact (h.prior hp) x
  have hc := eval_bounds h.compact (h.prior hm) x
  rw [add_dotProduct] at hb
  rw [sub_dotProduct] at hc
  have hn := eval_ne ⟨_,h.prior hp⟩ x
  have ht := eval_compact h.compact x
  have hr := h.pair hp hm
  unfold mid at hr
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
  · obtain ⟨u,hu,he⟩ := ht.sInf_mem hn
    change u ⬝ᵥ x = _ at he
    refine ⟨u,hu,?_⟩
    rw [half_dot,he,one_mul,one_mul]
    have hl : |d ⬝ᵥ x| ≤ sSup (evals S x)-p ⬝ᵥ x :=
      abs_le.mpr ⟨by linarith [hc.2],by linarith [hb.2]⟩
    linarith [le_abs_self (Y+(sSup (evals S x)+sInf (evals S x))/2-p ⬝ᵥ x)]
  obtain ⟨u,hu,he⟩ := ht.sSup_mem hn
  change u ⬝ᵥ x = _ at he
  refine ⟨u,hu,?_⟩
  rw [half_dot,he]
  have hl : |d ⬝ᵥ x| ≤ p ⬝ᵥ x-sInf (evals S x) :=
    abs_le.mpr ⟨by linarith [hb.1],by linarith [hc.1]⟩
  linarith [neg_le_abs (Y+(sSup (evals S x)+sInf (evals S x))/2-p ⬝ᵥ x)]

theorem pair_bound (hD : 0 < D) (h : Chain D F z x y)
    (hp : p+d ∈ F 2 i) (hm : p-d ∈ F 2 i) (hq : q ∈ F 2 (other i)) :
    |d ⬝ᵥ y| ≤ passivePeak D - 1 := by
  let η := outwardUnit (d ⬝ᵥ y)
  let s := fun j => η*outwardUnit (d j)
  have hs (j) : |s j| = 1 := by simp [s,η,abs_mul]
  have hη : |η|=1 := outward_abs _
  have hd (j) : η*s j*d j = |d j| := by
    unfold s
    rw [←mul_assoc,coord_square hη,one_mul,outward_mul]
  obtain ⟨u,hu,heu⟩ := endpoint (h.next i) hp hm (hs i)
  obtain ⟨v,hv,hev⟩ := endpoint (h.next (other i)) (p := q) (d := 0)
    (by simpa) (by simpa) (hs (other i))
  rw [zero_dotProduct,abs_zero,mul_zero,zero_div,sub_zero] at hev
  have ht := physical hD h hp hm hq hu hv hs hη hd
  have he : |d ⬝ᵥ y| = |d i| * (s i*y i)+|d (other i)| * (s (other i)*y (other i)) := by
    rw [←hd i,←hd (other i),show |d ⬝ᵥ y|=η*(d ⬝ᵥ y) from (outward_mul _).symm,dot i]
    linear_combination -η*d i*y i*coord_square (hs i) -
      η*d (other i)*y (other i)*coord_square (hs (other i))
  have hi := h.pair hp hm
  have hb : |d i|+|d (other i)| ≤ 2*D := by linarith [hi i,hi (other i)]
  have hr : |d ⬝ᵥ x| ≤ 1 := by
    linarith [(h.next i).pair hp hm,abs_nonneg (y i+mid (evals (F 1 i) x)-p ⬝ᵥ x)]
  rw [he,passivePeak]
  linarith [mul_le_mul_of_nonneg_left heu (abs_nonneg (d i)),
    mul_le_mul_of_nonneg_left hev (abs_nonneg (d (other i))),
    mul_le_of_le_one_right (sub_nonneg.mpr hb) hr]

theorem upper (hD : 0 < D) {A : Plant 2} {x : ℕ → Point}
    (h : centerBlock F x A) (hs : spanBound D (F 0)) : ‖x 3‖ ≤ passivePeak D :=
  block_end h (by unfold passivePeak;positivity) fun _ _ _ _ => pair_bound hD (block_chain h hs)

