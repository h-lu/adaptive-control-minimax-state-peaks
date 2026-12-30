module

public import PeakReview.Proofs.AlignedLoss

/-! The two extreme rows jointly bound a determinant in the opposite orientation. -/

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

theorem pair_residual {S : Set Point} {Y : ℝ} (h : ∀ d ∈ S, |Y-(d-v) ⬝ᵥ z| ≤ 1)
    (hd : d ∈ S) (hw : w ∈ S) : |(d-w) ⬝ᵥ z| ≤ 2 := by
  have h₁ := h d hd
  have h₂ := h w hw
  rw [sub_dotProduct,abs_le] at h₁ h₂
  rw [sub_dotProduct,abs_le]
  constructor <;> linarith

theorem Data.widest (h : Data p) (ht : 1 ≤ p.t) :
    ∃ d : Point, d p.i=2*p.D*p.a ∧ |d ⬝ᵥ p.z| ≤ 2 ∧ |d ⬝ᵥ p.pre| ≤ 2 := by
  obtain ⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩ := (closed_row h.band.new p.i).extrema p.i
  have hp (d) (hd : d ∈ p.F (p.t+1) p.i) :
      |p.z p.i-(d-center (p.F (p.t-1) p.i)) ⬝ᵥ p.pre| ≤ 1 := by
    have hc := h.prefix.strips le_rfl ⟨le_rfl,Nat.sub_le p.t 1⟩ hd
    rw [Nat.sub_add_cancel ht] at hc
    exact hc
  exact ⟨u-v,by rw [Pi.sub_apply,he,hf,mul_assoc,Trial.a,Tape.radAt,width_mul h.pos];ring,
    pair_residual (h.band.data p.i) hu hv,pair_residual hp hu hv⟩

theorem Data.det (h : Data p) (ht : 1 ≤ p.t) :
    p.a* |p.z p.i*secondN p-p.z p.j*firstM p| ≤ 1/p.D*p.nMag+p.v := by
  obtain ⟨d,hd,hz,hp⟩ := h.widest ht
  have he : (d ⬝ᵥ p.z)*secondN p-p.D*(d ⬝ᵥ p.pre)*p.z p.j =
      2*p.D*p.a*(p.z p.i*secondN p-p.z p.j*firstM p) := by
    rw [dot p.i,dot p.i,hd,secondN,firstM,Trial.j]
    ring
  have hm := abs_sub ((d ⬝ᵥ p.z)*secondN p) (p.D*(d ⬝ᵥ p.pre)*p.z p.j)
  rw [he,abs_mul (2*_ * _),abs_of_nonneg (mul_nonneg (by have := h.pos;positivity) h.a0),
    abs_mul _ (secondN p),abs_mul _ (p.z p.j),abs_mul p.D,abs_of_pos h.pos] at hm
  have hl : 2*p.D*p.a* |p.z p.i*secondN p-p.z p.j*firstM p| ≤ 2*p.nMag+p.D*2*p.v :=
    hm.trans (add_le_add (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp h.pos.le) (abs_nonneg _)))
  apply le_of_mul_le_mul_left _ h.pos
  rw [mul_add,←mul_assoc p.D (1/p.D),mul_div_cancel₀ _ h.pos.ne']
  linarith only [hl]

theorem Data.opposite (h : Data p) (hs : 1 < p.s) (hv : 0 < p.v)
    (hp : p.z p.i*p.z p.j*firstM p*secondN p < 0) :
    p.a*p.m ≤ 1 ∨ p.a*p.s ≤ 1/p.D := by
  have he := h.det (h.step hs)
  rw [opposite_abs (show p.z p.i*secondN p*(p.z p.j*firstM p)<0 by linarith only [hp]),
    abs_mul,abs_mul] at he
  change p.a*(p.s*p.nMag+p.v*p.m) ≤ _ at he
  by_contra! hn
  linarith only [he,mul_lt_mul_of_pos_right hn.1 hv,mul_le_mul_of_nonneg_right hn.2.le (n0 p)]

theorem Data.direction (h : Data p) (hs : 1 < p.s) (hv : 0 < p.v)
    (hq : 0 ≤ q) (hm : q*p.m ≤ p.s) (hn : q*p.nMag ≤ p.v)
    (hμ : 0 ≤ m) (hμ' : m ≤ p.m) (hz : p.s ≤ R) (hz' : p.m ≤ p.D*R) :
    q*(2*p.f*m+p.s-2-p.v) ≤ 2*slack p ∨ p.a*p.s*m ≤ R := by
  rcases le_or_gt 0 (p.z p.i*p.z p.j*firstM p*secondN p) with hp|hp
  · left
    linarith only [h.aligned hs hv hp hq hm hn,
      mul_le_mul_of_nonneg_left hμ' (mul_nonneg hq h.f01.1)]
  right
  rcases h.opposite hs hv hp with ha|ha
  · have hh := (mul_le_mul_of_nonneg_left hμ' h.a0).trans ha
    linarith only [hz,mul_le_mul_of_nonneg_right hh (s0 p)]
  exact (mul_le_mul_of_nonneg_right ha hμ).trans
    (by rw [div_mul_eq_mul_div,div_le_iff₀ h.pos];linarith)

