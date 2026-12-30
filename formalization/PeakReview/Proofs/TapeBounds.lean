module

public import PeakReview.Proofs.ClipBudget

/-! Real consequences of the two most recent residual strips on an uncorrected trace. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

structure Prefix (T : Tape) (k : ℕ) : Prop where
  trace : T.trace k
  safe : ∀ j ≤ k, T.invariant j

def Data (p : Trial) := Prefix p.toTape p.t

theorem data (h : p.ready) : Data p := ⟨h.1,h.2⟩

theorem Prefix.pos (h : Prefix T k) : 0 < T.D := h.trace.1
theorem Prefix.maxD (h : Prefix T k) : T.D ≤ 4/3 := h.trace.2.1
theorem Prefix.zero (h : Prefix T k) : T.x 0 = 0 := h.trace.2.2.2.1
theorem Prefix.good (h : Prefix T k) (hl : l ≤ k+1) : StatePeaks.good T.D (T.F l) :=
  (h.trace.2.2.2.2.2.1 l hl).1

theorem Prefix.fits (h : Prefix T k) (hl : l ≤ k+1) : StatePeaks.fits (T.F l) T.A :=
  (h.trace.2.2.2.2.2.1 l hl).2

theorem Prefix.width (h : Prefix T k) (hl : l ≤ k+1) (i j) :
    0 ≤ T.radAt l i j ∧ T.radAt l i j ≤ 1 := width_bounds h.pos (h.good hl) i j

theorem strip_adjust {B : Rows 2} :
    |d ⬝ᵥ x-(y-coefficients B x) i| = |y i-(d-center (B i)) ⬝ᵥ x| := by
  rw [Pi.sub_apply,coefficients,sub_neg_eq_add,abs_sub_comm,sub_dotProduct,sub_sub_eq_add_sub]

theorem Prefix.strips (h : Prefix T k) (hl : l ≤ k) {j : ℕ} (hj : j ∈ Set.Icc (l-1) l)
    (hd : d ∈ T.F (l+1) i) : |T.x (j+1) i-(d-center (T.F j i)) ⬝ᵥ T.x j| ≤ 1 := by
  rw [←strip_adjust]
  exact (h.trace.2.2.2.2.2.2 _ hl).2.2 _ hj _ _ hd

theorem Prefix.band (h : Prefix T k) (hl : l ≤ k) :
    Band T.D (T.F l) (T.F (l+1)) (T.x l) (T.x (l+1)) :=
  ⟨h.pos,h.good (by omega),h.good (by omega),(h.trace.2.2.2.2.2.2 _ hl).2.1,
    fun _ _ hd => h.strips hl ⟨Nat.sub_le _ _,le_rfl⟩ hd⟩

theorem Prefix.norm (h : Prefix T k) (hl : l ≤ k+1) : ‖T.x l‖ ≤ P T.D := by
  cases l
  · rw [h.zero,norm_zero];exact (P_pos h.pos.le).le
  exact (h.band (Nat.le_of_succ_le_succ hl)).norm (h.safe _ (by omega))

theorem Prefix.previous (h : Prefix T k) (i : Fin 2) :
    let m := |T.D*T.x (k-1) i|
    let n := |T.D*T.x (k-1) (other i)|
    let a := T.radAt (k-1) i
    let b := T.radAt k i
    |T.x k i| ≤ 1+a i*m+a (other i)*n-2*max (b i*m) (b (other i)*n) := by
  dsimp only
  cases k with
  | zero => simp [h.zero]
  | succ k =>
    simp only [Nat.add_sub_cancel,abs_mul,abs_of_pos h.pos]
    have he := (h.band (Nat.le_succ k)).clip i
    rw [mul_assoc 2,mul_max_of_nonneg _ _ h.pos.le,mul_left_comm T.D (widths _ _ _ _),
      mul_left_comm T.D (widths _ _ _ _)] at he
    unfold Tape.radAt
    linarith

theorem Prefix.anti (h : Prefix T k) (i j) : T.radAt k i j ≤ T.radAt (k-1) i j := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (h.band (Nat.le_succ k)).anti i j

theorem Data.band (h : Data p) : Band p.D (p.F p.t) (p.F (p.t+1)) p.z p.after :=
  Prefix.band h le_rfl

theorem Data.pos (h : Data p) : 0 < p.D := h.band.pos
theorem Data.top (h : Data p) : p.D ≤ 4/3 := Prefix.maxD h

theorem Data.clip (h : Data p) :
    p.U ≤ 1/p.D+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.b*p.v) := by
  change |p.after p.i|/p.D ≤ _
  rw [div_le_iff₀ h.pos]
  have hc : |p.after p.i| ≤ 1+p.D*(p.f*p.s+p.e*p.v)-
      2*p.D*max (p.a*p.s) (p.b*p.v) := h.band.clip _
  linarith [div_mul_cancel₀ (1:ℝ) h.pos.ne']

