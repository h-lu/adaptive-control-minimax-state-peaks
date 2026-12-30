module

public import PeakReview.Proofs.RawData
public import PeakReview.Proofs.Signing

/-! A single diagonal sign change preserves both policy tests and the clipped gain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Blocks

open Store

variable {r : Run} {v f : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool}

variable {lam : ℝ} {ε g : Point} {B : Probe} {H : Plant 2}

theorem sign_ne (h : signs ε) (i) : ε i ≠ 0 := abs_pos.mp ((h i).symm ▸ zero_lt_one)

theorem abs_sign (h : signs ε) (z : Point) (i) : |signed ε z i| = |z i| := by
  rw [signed,abs_mul,h i,one_mul]

theorem one_sign (h : signs ε) (z : Point) : oneNorm (signed ε z) = oneNorm z := by
  rw [oneNorm,oneNorm,abs_sign h,abs_sign h]

theorem balance_sign (h : signs ε) (z : Point) : balance (signed ε z) = balance z := by
  rw [balance,balance,abs_sign h,abs_sign h]

theorem dom_sign (h : signs ε) (z : Point) : dominant (signed ε z) = dominant z := by
  simp [dominant,abs_sign h]

theorem ratio_sign (h : signs ε) (z x : Point) (i) :
    signed ε x i / signed ε z i = x i/z i :=
  mul_div_mul_left _ _ (sign_ne h i)

theorem wait_sign (h : signs ε) : waitTest D (signed ε z) (signed ε x) ↔ waitTest D z x := by
  simp only [waitTest,signed_norm h,one_sign h]

theorem now_sign (h : signs ε) : nowTest D (signed ε z) (signed ε x) ↔ nowTest D z x := by
  simp only [nowTest,signed_norm h,one_sign h,balance_sign h]

theorem gain_sign (h : signs ε) (z x : Point) :
    StatePeaks.gain (signed ε z) (signed ε x) = StatePeaks.gain z x := by
  simp only [StatePeaks.gain,dom_sign h,signed_norm h,balance_sign h,ratio_sign h,abs_sign h]

theorem dot_sign (h : signs ε) (p x : Point) : signed ε p ⬝ᵥ signed ε x = p ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [signed,signed,mul_mul_mul_comm,signed_sq h,one_mul]

theorem sub_sign (ε x y : Point) : signed ε (x-y) = signed ε x - signed ε y := by
  funext i;simp [signed,mul_sub]

theorem smul_sign (ε : Point) (c : ℝ) (x : Point) : signed ε (c • x) = c • signed ε x := by
  funext i;simp [signed,mul_left_comm]

def reorient (ε : Point) (B : Probe) : Probe :=
  ⟨B.i,conjugate ε B.H,signed ε B.d,signed ε B.z,signed ε B.w⟩

theorem x_sign (h : signs ε) (B : Probe) : (reorient ε B).x = signed ε B.x := by
  rw [Probe.x,Probe.x,reorient];simp only [signed_mul h,signed_add]

theorem s_sign (h : signs ε) (B : Probe) : (reorient ε B).s = B.s := by
  rw [Probe.s,x_sign h];exact dot_sign h _ _

theorem second_sign (h : signs ε) (B : Probe) (D lam : ℝ) (w : Point) :
    (reorient ε B).second D lam (signed ε w) = signed ε (B.second D lam w) := by
  rw [Probe.second,x_sign h,Probe.second,signed_add,smul_sign,sub_sign,smul_sign]
  change D • (conjugate ε B.H *ᵥ signed ε B.x - _) + _ = _
  rw [signed_mul h]

