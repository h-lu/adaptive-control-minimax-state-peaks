module

public import PeakReview.Proofs.Blade

/-! The first reflection for two arbitrary normalized rows, with the one-component version. -/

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

theorem first_signed (h : Trial p d u z X m) (h' : Second q v z Y l) (hr : 0 ≤ -(d ⬝ᵥ z)) :
    |det q v d * X-det p u d * Y| ≤ 3 := by
  let α := X+m-p ⬝ᵥ z
  let β := X+m-u ⬝ᵥ z
  let r := -(d ⬝ᵥ z)
  let g := Y+l-q ⬝ᵥ z
  let b := Y+l-v ⬝ᵥ z
  have ha : |α+r| ≤ 1 ∧ |α-r| ≤ 1 :=
    abs_pair.mpr (by rw [show r = _ from rfl,abs_neg];exact h.pair)
  have hb : |β| ≤ 1 := h.res
  have he := Cross.crossBound (lift p α) (lift d r) (lift u β) (lift q g) (lift v b) hr
    (by rw [lift_plus];exact lift_box h.plus ha.1)
    (by rw [lift_minus];exact lift_box h.minus ha.2)
    (lift_box h.last hb) (lift_box h'.left h'.res) (lift_box h'.right h'.res')
  have hK : halfCross (lift p α - lift u β) (lift d r) = blade z (det p u d) := blades ..
  have hL : halfCross (lift q g - lift v b) (lift d r) = blade z (det q v d) := blades ..
  let k := det p u d
  let j := det q v d
  let a := j*(2*m-(p-β • d) ⬝ᵥ z)
  let c := k*(2*l-q ⬝ᵥ z)
  let T := j*(X+m)-k*(Y+l)+j*(α-r*β)-k*g
  dsimp only at he
  rw [hK,hL,show blade z j ⬝ᵥ lift u β = _ from blade_dot z j u (X+m),
    show blade z k ⬝ᵥ lift q g = _ from blade_dot z k q (Y+l)] at he
  change |T|+|blade z k 0|+|blade z k 1|+|blade z j 0|+|blade z j 1| ≤ 6 at he
  have ha' : |a| ≤ |blade z j 0|+|blade z j 1| := blade_le _ (h.center β hb)
  have hc' : |c| ≤ |blade z k 0|+|blade z k 1| := blade_le _ h'.center
  have hh : |2*(j*X-k*Y)| ≤ |T|+|a|+|c| := by
    rw [show 2*(j*X-k*Y) = T-a+c by
      unfold T a c α g r
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
      ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  change |j*X-k*Y| ≤ 3
  linarith

theorem first (h : Trial p d u z X m) (h' : Second q v z Y l) :
    |det q v d * X-det p u d * Y| ≤ 3 := by
  rcases le_total (d ⬝ᵥ z) 0 with hr|hr
  · exact first_signed h h' (neg_nonneg.mpr hr)
  have he := first_signed h.flip h' (by rw [neg_dotProduct,neg_neg];exact hr)
  rwa [show det q v (-d)*X-det p u (-d)*Y = -(det q v d*X-det p u d*Y) by
    simp [det,cross];ring,abs_neg] at he

theorem only_first (h : Trial p d u z X m) (h' : Second q v z Y l) :
    |det q v d * X| ≤ 3 := by
  let w := (1/2 : ℝ) • (q-v)
  have hw (i) : |w i| ≤ 1 := by
    simp only [w,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [abs_sub (q i) (v i),h'.left i,h'.right i]
  have he : |w ⬝ᵥ z| ≤ 1 := by
    unfold w
    rw [smul_dotProduct,sub_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    suffices |q ⬝ᵥ z - v ⬝ᵥ z| ≤ 2 by linarith
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h'.res).1,(abs_le.mp h'.res).2,
      (abs_le.mp h'.res').1,(abs_le.mp h'.res').2]
  have hg : Second w (-w) z 0 0 := by
    refine ⟨hw,fun j => by rw [Pi.neg_apply,abs_neg];exact hw _,by simpa only [add_zero,zero_sub,abs_neg] using he,
      by simpa only [add_zero,zero_sub,neg_dotProduct,neg_neg] using he,?_⟩
    simp only [mul_zero,zero_sub,abs_neg]
    simpa only [width,one_mul,show other 0 = 1 from rfl] using box_dot (p := w) (D := 1) hw 0 z
  have hj : det w (-w) d = det q v d := by
    unfold det
    rw [show w- -w=q-v by unfold w;module]
  simpa only [hj,mul_zero,sub_zero] using first h hg

