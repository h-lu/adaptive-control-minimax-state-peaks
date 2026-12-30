module

public import PeakReview.Proofs.Cubic
public import PeakReview.Proofs.LossRows

/-! The forced corner and the row with both coordinate intervals still full. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

theorem coefficient_zero (n : ℕ) (hD : 0 ≤ D) : coefficient n D [0] = 0 := by
  rw [coefficient_eq,rows_zero,prior_coefficients hD]
  rw [rows_zero];exact pop_of_good (prior_good _ hD)

theorem coefficient_first (hD : 0 ≤ D) (hx : ‖x‖ ≤ 1) : coefficient 2 D [0,x] = 0 := by
  have he := first_rows (K := coefficient 2 D) (F := prior 2 D)
    (x := x) (by rwa [coefficient_zero _ hD,sub_zero])
  rw [coefficient_eq,he,prior_coefficients hD]
  rw [he];exact pop_of_good (prior_good _ hD)

theorem center_full {S : Set Point} (hs : S ⊆ box 2 D) (hp : Loss.line D ∈ S)
    (hm : -Loss.line D ∈ S) : center S = 0 := by
  have h (i : Fin 2) (p) (hp : p ∈ S) : -D ≤ p ⬝ᵥ axis i ∧ p ⬝ᵥ axis i ≤ D := by
    rw [dot_axis];exact abs_le.mp (hs hp i)
  ext i
  rw [center]
  fin_cases i
  · change mid (evals S (axis 0)) = 0
    rw [mid_eq (h 0) ⟨_,hm,by rw [dot_axis];rfl⟩ ⟨_,hp,by rw [dot_axis];rfl⟩]
    simp
  change mid (evals S (axis 1)) = 0
  rw [mid_eq (h 1) ⟨_,hp,by rw [dot_axis];rfl⟩
    ⟨_,hm,by rw [dot_axis];simp [Loss.line]⟩]
  simp

theorem center_single {S : Set Point} (hp : p ∈ S) (he : ∀ u ∈ S, u=p) : center S = p := by
  ext i
  have h (u) (hu : u ∈ S) : p i ≤ u ⬝ᵥ axis i ∧ u ⬝ᵥ axis i ≤ p i := by
    rw [dot_axis,he u hu];exact ⟨le_rfl,le_rfl⟩
  rw [center,mid_eq h ⟨p,hp,dot_axis p i⟩ ⟨p,hp,dot_axis p i⟩]
  ring

namespace Bad

def height (q : ℝ) := 1+2*q
def ratio (q : ℝ) := (2*q-1)/(1+4*q)
def offset (q : ℝ) := ratio q*height q
def first (D q : ℝ) := Loss.first (q/D)
def second (q : ℝ) : Point := ![offset q,height q]
def third (D q : ℝ) : Point := ![1+D*(height q-offset q),-1]
def alt (D q : ℝ) : Point := ![D,D-2*D*ratio q]
def rows (D q : ℝ) := update (prior 2 D) (first D q) (second q)

structure Range (D q : ℝ) : Prop where
  pos : 1 < q
  le : q ≤ D
  top : q ≤ cap

theorem Range.Dpos (h : Range D q) : 0 < D := lt_trans zero_lt_one (h.pos.trans_le h.le)

theorem Range.unit (h : Range D q) : ‖first D q‖ ≤ 1 := by
  have he : |q/D| ≤ 1 := by
    rw [abs_of_pos (div_pos (zero_lt_one.trans h.pos) h.Dpos),div_le_one h.Dpos]
    exact h.le
  rw [norm_iff zero_le_one]
  intro i
  fin_cases i <;> exact he

theorem Range.bounds (h : Range D q) : 0 ≤ ratio q ∧ ratio q ≤ 1 ∧ |offset q| ≤ 1 := by
  have hq := h.pos
  have hp : 0 < 1+4*q := by linarith
  have hr : 0 ≤ ratio q := div_nonneg (by linarith) hp.le
  have ht : 4*q^2 ≤ 4*cap^2 := by nlinarith [h.top]
  refine ⟨hr,(div_le_one hp).mpr (by linarith),?_⟩
  rw [offset,abs_of_nonneg (mul_nonneg hr (by unfold height;linarith)),ratio,div_mul_eq_mul_div,
    div_le_one hp,height]
  nlinarith [cap_eq,h.top,mul_nonneg (sub_nonneg.mpr h.top) (show 0 ≤ cap+q-1 by linarith [h.top])]

theorem Range.eqn (h : Range D q) : 2*q*(1-ratio q) = 1+offset q := by
  have hh : 0 < 1+4*q := by linarith [h.pos]
  have he : ratio q*(1+4*q) = 2*q-1 := div_mul_cancel₀ _ hh.ne'
  unfold offset height
  linarith

theorem Range.members (h : Range D q) :
    Loss.line D ∈ rows D q 0 ∧ -Loss.line D ∈ rows D q 0 ∧ alt D q ∈ rows D q 0 ∧
    Loss.top D ∈ rows D q 1 := by
  obtain ⟨hp,hm,ht,_⟩ := Loss.prior_lines h.Dpos.le
  have he : D*(q/D)=q := mul_div_cancel₀ _ h.Dpos.ne'
  have hu : Loss.line D ⬝ᵥ first D q = 0 := by
    simp [Loss.line,first,Loss.first,dotProduct,Fin.sum_univ_two]
  refine ⟨⟨hp,?_⟩,⟨hm,?_⟩,⟨?_,?_⟩,⟨ht,?_⟩⟩
  · rw [hu,zero_sub,abs_neg];exact h.bounds.2.2
  · rw [neg_dotProduct,hu,neg_zero,zero_sub,abs_neg];exact h.bounds.2.2
  · intro i
    fin_cases i
    · exact (abs_of_pos h.Dpos).le
    change |D-2*D*ratio q| ≤ D
    rw [abs_le];constructor <;> nlinarith [h.Dpos,h.bounds.1,h.bounds.2.1]
  · have he' : alt D q ⬝ᵥ first D q = 1+offset q := by
      rw [←h.eqn]
      simp [alt,first,Loss.first,dotProduct,Fin.sum_univ_two,he]
      linarith [congrArg (fun r => ratio q*r) he]
    rw [he',show second q 0 = offset q from rfl,add_sub_cancel_right,abs_one]
  simp [Loss.top,first,Loss.first,dotProduct,Fin.sum_univ_two,second,he,height]
  rw [show q+q-(1+2*q) = -1 by ring];norm_num

