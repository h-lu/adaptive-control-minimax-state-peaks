module

public import PeakReview.Proofs.PlaneAttack

/-! Bounding the third-state radius using the two possible rows in one coordinate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

theorem gain (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ D) (hb : 0 ≤ b) (hb' : b ≤ D)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (_ht : 0 ≤ t) (ht' : t ≤ 1) :
    a*(radius D s t-2*max (a*s) (b*t)) + b*radius D s t ≤ P D-1 := by
  let E := D*(a+b)
  have hE : 0 ≤ E := mul_nonneg hD (by linarith)
  have hmax : E ≤ 2*D^2 := by unfold E;nlinarith
  have hcross : E-a*b ≤ D^2 := by
    unfold E
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
  have he : a*(radius D s t-2*max (a*s) (b*t)) + b*radius D s t =
      a+b+E*s+E*t-2*a*max (a*s) (b*t) := by unfold E radius; ring
  rw [he,P]
  have hEs := mul_le_of_le_one_right hE hs'
  have hEt := mul_le_of_le_one_right hE ht'
  rcases le_total a b with h|h
  · have hmt := mul_le_mul_of_nonneg_left (le_max_right (a*s) (b*t)) ha
    have hdiff : 0 ≤ E-2*a*b := by unfold E;nlinarith
    linarith [mul_le_of_le_one_right hdiff ht']
  have hms := mul_le_mul_of_nonneg_left (le_max_left (a*s) (b*t)) ha
  rcases le_total (2*a^2) E with h'|h'
  · linarith [mul_le_of_le_one_right (sub_nonneg.mpr h') hs',mul_le_mul_of_nonneg_left h ha]
  linarith [mul_le_mul_of_nonneg_right h' hs]

theorem dot_le (i : Fin 2) (p x : Point) :
    |p ⬝ᵥ x| ≤ |p i| * |x i| + |p (other i)| * |x (other i)| := by
  rw [dot i,←abs_mul,←abs_mul];exact abs_add_le _ _

theorem box_dot (hp : p ∈ box 2 D) (i : Fin 2) (x : Point) :
    |p ⬝ᵥ x| ≤ D*(|x i|+|x (other i)|) := by
  rw [mul_add]
  exact (dot_le i p x).trans (add_le_add (mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)))

theorem obs_le (hp : populated (update (prior 2 D) x y)) (i j : Fin 2) :
    |y j| ≤ radius D |x i| |x (other i)| := by
  obtain ⟨p,hp,hr⟩ := hp j
  unfold radius
  linarith [abs_sub_abs_le_abs_sub (y j) (p ⬝ᵥ x),abs_sub_comm (y j) (p ⬝ᵥ x),box_dot hp i x]

theorem dot_lower (i : Fin 2) (p x : Point) :
    2*max (|p i| * |x i|) (|p (other i)| * |x (other i)|) ≤
      |p ⬝ᵥ x|+|p i| * |x i|+|p (other i)| * |x (other i)| := by
  rw [dot i,←abs_mul,←abs_mul]
  generalize p i*x i = a
  generalize p (other i)*x (other i) = b
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h]
    linarith [abs_sub_abs_le_abs_sub b (-a),abs_neg a,sub_neg_eq_add b a,abs_sub_comm b (-a),
      show |b- -a|=|a+b| by rw [sub_neg_eq_add,add_comm]]
  rw [max_eq_left h]
  linarith [abs_sub_abs_le_abs_sub a (-b),abs_neg b,show |a- -b|=|a+b| by rw [sub_neg_eq_add]]

theorem pair_obs {m : Point} (hp : m+d ∈ update (prior 2 D) x y i)
    (hm : m-d ∈ update (prior 2 D) x y i) :
    |y i| ≤ radius D |x i| |x (other i)| -
       2*max (|d i| * |x i|) (|d (other i)| * |x (other i)|) := by
  obtain ⟨hb,ho⟩ := updated_pair.mp ⟨hp,hm⟩
  unfold radius
  linarith [abs_sub_abs_le_abs_sub (y i) (m ⬝ᵥ x),dot_le i m x,dot_lower i d x,
    mul_le_mul_of_nonneg_right (hb i) (abs_nonneg (x i)),
    mul_le_mul_of_nonneg_right (hb (other i)) (abs_nonneg (x (other i)))]

theorem third_radius (hD : 0 ≤ D) (hx : ‖x‖ ≤ 1) (hp : populated (update (prior 2 D) x y)) :
    ‖y‖ ≤ 1+2*D ∧ ∀ i, rad (evals (update (prior 2 D) x y i) y) ≤ P D-1 := by
  have h := (norm_iff zero_le_one).mp hx
  have hg := update_good (prior_good _ hD) hp
  constructor
  · rw [norm_iff (by positivity)]
    intro i
    refine (obs_le hp i i).trans ?_
    unfold radius
    nlinarith [h i,h (other i)]
  intro i
  obtain ⟨m,d,hm,hp',he⟩ := (rad_greatest (hp i) (hg i).2.1 y).1
  have hb (j) : |d j| ≤ D := by linarith [(updated_pair.mp ⟨hm,hp'⟩).1 j,abs_nonneg (m j)]
  rw [he]
  exact (dot_le i d y).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (pair_obs hm hp') (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (obs_le hp i (other i)) (abs_nonneg _))).trans
    (gain hD (abs_nonneg _) (hb _) (abs_nonneg _) (hb _) (abs_nonneg _) (h _) (abs_nonneg _) (h _)))

