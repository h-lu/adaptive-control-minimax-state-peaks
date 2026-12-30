module

public import PeakReview.Proofs.EndpointTests

/-! Applying the endpoint inequalities to the first response in the steep case. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Passive

variable {a b h m e f A B C F J X Y Z U W R M L T : ℝ}

variable {r t : ℝ}

def cut (b m : ℝ) := min (1-b) (1-b/2-m)

structure Response (b A h m e f F B X Z t U W r R M : ℝ) : Prop extends Reduced b A h m e f F B where
  Zpos : 0 ≤ Z
  reg : r = A*b*Z + b*t
  row : U = h*Z+m*t
  row' : W = e*Z+f*t
  absr : R = |r|
  smallr : R ≤ 1
  upper : W ≤ 1
  usable : U ≤ M
  lowerM : R/2 ≤ M
  upperM : M ≤ 1-R/2
  base : X ≤ 1+(1-A*b/2)*Z+(1-b/2)* |t|-R-M
  signed : X ≤ 1+(1-A*b/2-(1-b))*Z+(1-b/2)* |t|-R-M ∨
    (t < 0 → X ≤ 1+(1-A*b/2)*Z+(cut b m+b/2)* |t|-R-M)

variable (s : Response b A h m e f F B X Z t U W r R M)

include s

theorem Response.offset : |t| ≤ A*Z+R/b := by
  have h₀ := mul_nonneg (mul_nonneg s.nonneg s.pos.le) s.Zpos
  rw [abs_le]
  have h₁ : -(A*Z+R/b) ≤ t := by
    have ht := neg_le_abs r
    have he : -(t+A*Z) ≤ R/b := (le_div_iff₀ s.pos).mpr (by linarith [s.reg,s.absr])
    linarith
  have h₂ : t-A*Z ≤ R/b := (le_div_iff₀ s.pos).mpr (by linarith [s.reg,s.absr,le_abs_self r])
  exact ⟨h₁,by linarith⟩

theorem Response.shift {c d : ℝ} (hc : 0 ≤ c)
    (hx : X ≤ 1+(1-A*b/2-d)*Z+(c+b/2)* |t|-R-M) :
    X ≤ 1+(1+A*c-d)*Z+c*(R/b)-R/2-M := by
  have he := mul_le_mul_of_nonneg_left s.offset (show 0 ≤ c+b/2 by linarith [s.pos])
  linarith [show b*(R/b) = R from mul_div_cancel₀ _ s.pos.ne']

theorem Response.transport : B*Z ≤ b*W+A*b*M-F*r := by
  have he : B*Z=b*W+A*b*U-F*r := by rw [s.factor,s.row,s.row',s.reg,s.slope];ring
  linarith [mul_le_mul_of_nonneg_left s.usable (mul_nonneg s.nonneg s.pos.le)]

theorem Response.positive_case (hr : 0 ≤ r) : B*X ≤ 3 := by
  have hr' := s.absr.trans (abs_of_nonneg hr)
  have hc := sub_nonneg.mpr s.top
  have hj := mul_le_of_le_one_left hc s.small.le
  have hjo : 0 ≤ 1+A*(1-b) := by linarith [mul_nonneg s.nonneg hc]
  have hx : X ≤ 1+(1+A*(1-b))*Z+(1-b)*(R/b)-R/2-M := by
    have hh := s.shift (d := 0) hc (by ring_nf;convert s.base using 1;ring)
    simpa using hh
  apply s.test hjo (by linarith) (hr'.symm ▸ hr) s.smallr s.lowerM s.upperM
    (L := -F) _ hx (s.regular hjo (by linarith))
  rw [hr']
  linarith [s.transport,mul_le_of_le_one_right s.pos.le s.upper]

theorem Response.negative_case (hr : r < 0) : B*X ≤ 3 := by
  have hr' := s.absr.trans (abs_of_neg hr)
  have hc := sub_nonneg.mpr s.top
  have hr₀ : 0 ≤ R := s.absr.symm ▸ abs_nonneg _
  have hz : B*Z ≤ b+A*b*M+F*R := by
    rw [hr']
    linarith [s.transport,mul_le_of_le_one_right s.pos.le s.upper]
  rcases s.signed with hs|hs
  · have hj := mul_le_of_le_one_left hc s.small.le
    have hjo : 0 ≤ b+A*(1-b) := add_nonneg s.pos.le (mul_nonneg s.nonneg hc)
    apply s.test hjo (by linarith) hr₀ s.smallr s.lowerM s.upperM hz _ s.minus
    have hh := s.shift (d := 1-b) hc (by convert hs using 1;ring)
    rw [show 1+A*(1-b)-(1-b)=b+A*(1-b) by ring] at hh
    exact hh
  have ht : t < 0 := by
    apply neg_of_mul_neg_right _ s.pos.le
    linarith [s.reg,mul_nonneg (mul_nonneg s.nonneg s.pos.le) s.Zpos]
  let C := cut b m
  have hc₀ : 0 ≤ C := le_min hc (by linarith [s.mh])
  have hc₁ : C ≤ 1-b := min_le_left _ _
  have hm : m ≤ 1-b/2-C := by linarith [show C ≤ 1-b/2-m from min_le_right _ _]
  have hjo : 0 ≤ 1+A*C := by linarith [mul_nonneg s.nonneg hc₀]
  have hj : 1+A*C ≤ 2-b := by linarith [mul_le_of_le_one_left hc₀ s.small.le]
  have hx : X ≤ 1+(1+A*C)*Z+C*(R/b)-R/2-M := by
    simpa only [sub_zero] using s.shift (d := 0) hc₀ (by simpa only [sub_zero] using hs ht)
  rcases le_or_gt (1+b+A+C*(1+A*b)) 3 with hd|hd
  · exact s.test hjo hj hr₀ s.smallr s.lowerM s.upperM hz hx ((s.plus hc₀ hm).trans hd)
  obtain ⟨hh,hf⟩ := s.advantage hc₀ hc₁ hm hd
  have hw : W ≤ U := by
    have hf' : A*Z+t ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ s.pos
      linarith [s.reg]
    linarith [s.row,s.row',mul_le_mul_of_nonneg_right hh s.Zpos,mul_le_mul_of_nonpos_right hf hf']
  apply s.test hjo hj hr₀ s.smallr s.lowerM s.upperM _ hx (s.coupled hc₀ hc₁ hm)
  have hw' := mul_le_mul_of_nonneg_left (hw.trans (s.usable.trans s.upperM)) s.pos.le
  have hh := s.transport
  rw [show r = -R by linarith] at hh
  linarith

