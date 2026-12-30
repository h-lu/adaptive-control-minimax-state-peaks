module

public import PeakReview.Proofs.FrameCuts

/-! Separate normalization of the row scale, the regressor scale and the noise radius. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s a b c R q : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Rebase

open Blocks Store

variable {ε v f g : Point} {F H : Rows 2} {S T : Set Point} {r : Run} {k l t m : ℕ}

def reduce (D : ℝ) (F : Rows 2) : Rows 2 := fun i => normRow D '' F i

theorem reduce_good (hD : 0 < D) (hf : good D F) : good 1 (reduce D F) := by
  intro i
  obtain ⟨hn,hc,hv,hb⟩ := hf i
  refine ⟨hn.image _,hc.image ?_,?_,?_⟩
  · unfold normRow;fun_prop
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨u,hu,rfl⟩ a b ha hb hab
    refine ⟨_,hv hp hu ha hb hab,?_⟩
    simp only [normRow,smul_add,smul_comm D⁻¹ a,smul_comm D⁻¹ b]
  rintro _ ⟨p,hp,rfl⟩
  exact normalize hD (hb hp)

theorem eval_reduce (D q : ℝ) (x p : Point) :
    normRow D p ⬝ᵥ (q • x) = q/D*(p ⬝ᵥ x) := by
  rw [dotProduct_smul,normRow,smul_dotProduct,smul_eq_mul,smul_eq_mul];ring

theorem reduce_mid (hf : good D F) (q : ℝ) (i) (x : Point) :
    mid (evals (reduce D F i) (q • x)) = q/D*mid (evals (F i) x) := by
  obtain ⟨hn,hc,_⟩ := hf i
  have he := (affine_eval (a := q/D) (b := 0) (x := x) (y := q • x) (e := normRow D) hn hc
    (fun _ => by rw [eval_reduce,add_zero])).1
  rw [add_zero] at he
  exact he

theorem centered_update (hf : good D F) (hD : 0 < D) (hq : 0 ≤ q)
    (hs : subsetRows H (update F x (y-predict F x))) :
    subsetRows (reduce D H) (centeredCut (reduce D F) (q • x) ((q/D) • y) (q/D)) := by
  rintro j _ ⟨p,hp,rfl⟩
  obtain ⟨ha,hb⟩ := hs j hp
  refine ⟨⟨p,ha,rfl⟩,?_⟩
  rw [dev,eval_reduce,reduce_mid hf,Pi.smul_apply,smul_eq_mul,←mul_sub,←mul_sub,
    abs_mul,abs_of_nonneg (div_nonneg hq hD.le)]
  apply mul_le_of_le_one_right (div_nonneg hq hD.le)
  rw [Pi.sub_apply,predict,sub_neg_eq_add] at hb
  rw [sub_right_comm,sub_sub]
  exact hb

def axes (i : Fin 2) (ε : Point) (D : ℝ) (F : Rows 2) := push i ε (reduce D F)

theorem axes_good (hD : 0 < D) (h : signs ε) (i : Fin 2) (hf : good D F) :
    good 1 (axes i ε D F) := push_good h i (reduce_good hD hf)

theorem axes_update (i : Fin 2) (h : signs ε) (hf : good D F) (hD : 0 < D) (hq : 0 ≤ q)
    (hs : subsetRows H (update F x (y-predict F x))) :
    subsetRows (axes i ε D H) (centeredCut (axes i ε D F)
      (q • frame i ε x) ((q/D) • frame i ε y) (q/D)) := by
  rw [←scale,←scale]
  exact push_cut h i (reduce_good hD hf) (centered_update hf hD hq hs)

theorem axes_gap (h : signs ε) (hD : 0 < D) (hd : frame i ε (gap (normRow D f) (normRow D g)) = d)
    (x : Point) : |(f-g) ⬝ᵥ x|/2 = |D*(d ⬝ᵥ frame i ε x)| := by
  rw [←hd,inner h,←smul_eq_mul,←smul_dotProduct,gap,smul_comm,smul_sub,undo hD,undo hD,
    smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

theorem axes_pair (h : signs ε) (hd : frame i ε (gap (normRow D f) (normRow D g)) = d)
    (hf : f ∈ F i) (hg : g ∈ F i) :
    pairIn (axes i ε D F 0) (rot i ε 0 (ave (normRow D f) (normRow D g))) d :=
  push_pair (F := reduce D F) h hd ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩

theorem axes_other (i : Fin 2) (ε : Point) (D : ℝ) (hp : p ∈ F (other i)) :
    rot i ε 1 (normRow D p) ∈ axes i ε D F 1 := ⟨_,⟨_,hp,rfl⟩,rfl⟩

