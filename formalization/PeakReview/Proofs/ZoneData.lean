module

public import Statement

/-! The four section domains and the signed transfer identities before interpolation. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

variable {z : SecKey} {w : SectionData} {i j : Fin 2} {g p q : ℝ}

def domain (z : SecKey) (w : SectionData) : Prop :=
  match z.family with
  | .capped => w.p ≤ 1/2 ∧ 1 ≤ w.k+w.p ∧ max w.x w.y ≤ w.total-2*w.p
  | .large => w.p/2 ≤ w.q ∧ w.q ≤ w.p ∧ w.h z ≤ w.k ∧ 2*w.p ≤ 1+w.k-w.h z ∧
      2+2*w.p ≤ w.x+w.y ∧ 2*w.p ≤ w.q*(w.x+w.y-2*w.p)
  | .full => w.p ≤ w.q
  | .wide => w.p ≤ w.q ∧ 2+2/w.q < sectionRadius z w z.row

structure Data (z : SecKey) (w : SectionData) : Prop where
  p : 0 < w.p
  p₁ : w.p ≤ 1
  k : 0 < w.k
  k₁ : w.k ≤ 1
  u : w.u ∈ Set.Icc 0 w.k
  v : w.v ∈ Set.Icc 0 w.p
  a : w.a z ∈ Set.Icc (0:ℝ) 1
  cap : ∀ i, w.response i ∈ Set.Icc 0 (w.top z i)
  zone₀ : z.zone = 0 → w.k*w.x ≤ w.y
  zone₁ : z.zone = 1 → w.y ≤ w.k*w.x
  link : w.p*w.s = (z.e : ℝ)*w.a z*w.x-z.ε*w.b*w.y
  s : |w.s| ≤ w.q
  q : w.q ≤ 1/2
  region : domain z w

theorem data (h : sectionDomain z w) : Data z w :=
  let ⟨⟨hp,hp'⟩,⟨hk,hk'⟩,hu,hv,ha,hc,h₀,h₁,h,hq,hq',hd⟩ := h
  ⟨hp,hp',hk,hk',hu,hv,ha,hc,h₀,h₁,h,hq,hq',hd⟩

theorem signed (z : SecKey) (w : SectionData) :
    (z.e:ℝ)*w.a z = w.u+z.σ*w.v := by
  unfold SectionData.a SecKey.e
  split <;> push_cast <;> ring

namespace Data

variable (d : Data z w)

theorem valid (d : Data z w) : sectionDomain z w :=
  ⟨⟨d.p,d.p₁⟩,⟨d.k,d.k₁⟩,d.u,d.v,d.a,d.cap,d.zone₀,d.zone₁,d.link,d.s,d.q,d.region⟩

include d

theorem b : w.b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg d.u.1 d.k.le,(div_le_one d.k).mpr d.u.2⟩

theorem kb : w.k*w.b = w.u := mul_div_cancel₀ _ d.k.ne'

theorem x : 0 ≤ w.x := (d.cap 0).1
theorem y : 0 ≤ w.y := (d.cap 1).1
theorem q₀ : 0 ≤ w.q := (abs_nonneg _).trans d.s

theorem pη : w.p*w.η z = (z.τ:ℝ)*(w.k*w.x-z.ε*w.y) := by
  rw [SectionData.η,mul_div_cancel₀ _ d.p.ne']
  rcases show z.zone = 0 ∨ z.zone = 1 ∨ z.zone = 2 from by
    generalize z.zone = k;fin_cases k <;> decide with h|h|h
  · simp [SecKey.ε,SecKey.τ,h,abs_of_nonpos (sub_nonpos.mpr (d.zone₀ h))]
  · simp [SecKey.ε,SecKey.τ,h,abs_of_nonneg (sub_nonneg.mpr (d.zone₁ h))]
  have hp := add_nonneg (mul_nonneg d.k.le d.x) d.y
  simp [SecKey.ε,SecKey.τ,h,abs_of_nonneg hp]

theorem zero : transferZero z w = 0 := by
  rw [transferZero,←d.kb]
  linear_combination -2*w.p*w.k*d.link

theorem left :
    w.p*w.a z*w.η z = (z.e : ℝ)*z.τ*(w.k*w.p*w.s-z.σ*z.ε*w.v*w.y) := by
  have h : w.k*w.p*w.s-z.σ*z.ε*w.v*w.y = z.e*w.a z*(w.k*w.x-z.ε*w.y) := by
    linear_combination w.k*d.link - (z.ε:ℝ)*w.y*d.kb + (z.ε:ℝ)*w.y*signed z w
  rw [h]
  have he : (z.e:ℝ)^2 = 1 := by unfold SecKey.e;split <;> norm_num
  linear_combination w.a z*d.pη -
    ((z.τ:ℝ)*w.a z*(w.k*w.x-z.ε*w.y))*he

theorem right :
    w.p*w.b*w.η z = (z.τ : ℝ)*(w.p*w.s-z.σ*w.v*w.x) := by
  have h : w.p*w.s-z.σ*w.v*w.x = w.b*(w.k*w.x-z.ε*w.y) := by
    linear_combination d.link + w.x*signed z w - w.x*d.kb
  rw [h]
  linear_combination w.b*d.pη

