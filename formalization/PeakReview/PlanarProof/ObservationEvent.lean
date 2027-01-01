module

public import PeakReview.PlanarProof.AxisQuote

/-! Selecting a signed center without changing the real vectors. The
maximum defining the bias selects the sign in domain zero. In domain
one the half-separation bound selects it. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof.Observation
open Plane Mesh Mesh.E4

structure Event (i : Fin 12) (p : Mix) : Prop where
  domain : mixDomain (i.val/4) p
  short : i.val/4 < 2
  side : mixSign i p
  bad : ¬ mixGoal p

def zeta (p : Mix) := (oneNorm p.z)⁻¹
def eta (p : Mix) := (oneNorm p.v)⁻¹
def rayZ (p : Mix) := zeta p* |p.z 0|
def rayV (p : Mix) := eta p* |p.v 0|
def area (i : Fin 12) (p : Mix) :=
  Normal.gap (posBit i.val 0 == posBit i.val 1) (rayV p) (rayZ p)

def outer (p : Mix) (c : ℝ) := supportAt p.v p.z c 1 1 1
def inner (p : Mix) (c : ℝ) :=
  supportAt p.v p.z c (1-p.a) (1-p.b) (1-gainZ p)

structure Choice (i : Fin 12) (p : Mix) (c : ℝ) (sg : Bool) : Prop extends Event i p where
  magnitude : |c| = |p.v 0|
  lhs : Aligned c (polarity sg |p.v 0|) (p.z 0) (p.v 0)
  rhs : Aligned c (polarity (sg == (posBit i.val 0 == posBit i.val 1)) |p.v 0|) (p.z 1) (p.v 1)
  selected : if i.val/4 = 1 then 2*p.F ≤ inner p c+outer p (-c)
             else 2*p.F ≤ 2*inner p c+outer p (-c)-outer p c

structure Physical (p : Mix) : Prop where
  a : p.a ∈ Set.Icc (0:ℝ) 1
  b : p.b ∈ Set.Icc (0:ℝ) 1
  q : p.q ∈ Set.Icc (1/2:ℝ) (3/4)
  g : gainZ p ≤ 1
  r : gainV p ≤ p.q
  fp : 0 ≤ p.F
  gp : 0 ≤ p.G
  left : |p.v 0| ≤ 1+(1-p.a)* |p.z 0|+(1-p.b)* |p.z 1|-gainZ p
  right : |p.v 1| ≤ 1+oneNorm p.z
  first : p.F ≤ radius p - gainV p
  second : p.G ≤ measuredRad p.v p.z |p.v 1|
  star : p.F ≤ supportAt p.v p.z 0 (1-p.a/2) (1-p.b/2) (1-gainZ p/2)
  other : p.G ≤ supportAt p.v p.z 0 1 1 1
  zlo : 1 ≤ ‖p.z‖
  zhi : ‖p.z‖ ≤ 6
  vlo : 5/4 ≤ ‖p.v‖
  vlen : 2 ≤ oneNorm p.v

variable {i : Fin 12} {p : Mix} {c : ℝ} {sg : Bool}

namespace Event
variable (e : Event i p)
include e

theorem phys : Physical p := by
  obtain ⟨a,b,q,g,r,f,h,v,w,j,_,s,t,k,hr⟩ := e.domain
  have he := e.short
  have hu : 1 ≤ ‖p.z‖ ∧ ‖p.z‖ ≤ 6 ∧ 5/4 ≤ ‖p.v‖ ∧ 2 ≤ oneNorm p.v := by
    rcases hr with ⟨_,hl,_⟩|⟨_,hl,_⟩|⟨hn,_⟩
    · exact hl
    · exact hl
    omega
  exact ⟨a,b,q,g,r,f,h,v,w,j,t,s,t.trans k,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2⟩

theorem select : ∃ c sg, Choice i p c sg := by
  have he : ∃ c : ℝ, |c| = |p.v 0| ∧
      if i.val/4 = 1 then 2*p.F ≤ inner p c+outer p (-c)
      else 2*p.F ≤ 2*inner p c+outer p (-c)-outer p c := by
    by_cases h : i.val/4 = 1
    · have hl : p.F ≤ halfBound p.v p.z |p.v 0| p.a p.b (gainZ p) :=
        e.domain.2.2.2.2.2.2.2.2.2.2.1
      simp only [halfBound,le_div_iff₀ (by norm_num : (0:ℝ)<2),le_max_iff] at hl
      rcases hl with hu|hu
      · refine ⟨|p.v 0|,abs_abs _,?_⟩
        rw [ite_eq_left h];unfold inner outer;linarith only [hu]
      refine ⟨-|p.v 0|,by rw [abs_neg,abs_abs],?_⟩
      rw [ite_eq_left h,neg_neg];unfold inner outer;linarith only [hu]
    have h₀ : i.val/4 = 0 := by have := e.short;omega
    have hl := (regions e.domain).2.2.2 h₀
    simp only [biasBound,le_max_iff] at hl
    rcases hl with hu|hu
    · refine ⟨|p.v 0|,abs_abs _,?_⟩
      rw [ite_eq_right h];unfold inner outer;linarith only [hu]
    refine ⟨-|p.v 0|,by rw [abs_neg,abs_abs],?_⟩
    rw [ite_eq_right h,neg_neg];unfold inner outer;linarith only [hu]
  obtain ⟨c,hc,hr⟩ := he
  obtain ⟨sg,hl,hu⟩ := aligned e.side.1 e.side.2 hc
  exact ⟨c,sg,e,hc,hl,hu,hr⟩

theorem left : |p.v 0| + gainZ p + p.a* |p.z 0| + p.b* |p.z 1| ≤ 1+oneNorm p.z := by
  rw [oneNorm]
  linarith only [e.phys.left]

theorem top : |p.v 0| ≤ 1+oneNorm p.z := by
  linarith only [e.left,show 0 ≤ gainZ p from abs_nonneg _,
    mul_nonneg e.phys.a.1 (abs_nonneg (p.z 0)),mul_nonneg e.phys.b.1 (abs_nonneg (p.z 1))]

theorem lengths : 1 ≤ oneNorm p.z ∧ oneNorm p.z ≤ 12 ∧ oneNorm p.v ≤ 26 := by
  have hl := e.phys.zlo
  have hu := e.phys.zhi
  rw [norm_max] at hl hu
  rcases max_le_iff.mp hu with ⟨h₁,h₂⟩
  have ht : oneNorm p.z ≤ 12 := by rw [oneNorm];linarith only [h₁,h₂]
  refine ⟨hl.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))),ht,?_⟩
  rw [oneNorm]
  linarith only [e.top,e.phys.right,ht]

theorem zUnit : RealRay.Unit p.z (posBit i.val 1) (zeta p) (rayZ p) :=
  RealRay.unit e.side.1 (zero_lt_one.trans_le e.lengths.1)

theorem vUnit : RealRay.Unit p.v (posBit i.val 0) (eta p) (rayV p) :=
  RealRay.unit e.side.2 (by linarith only [e.phys.vlen])

theorem full (h : |c| = |p.v 0|) : (sliced p.z c 1 1 1).Nonempty := by
  have hu := exists_row (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg _) (z := p.z) (c := |p.v 0|)
    (by simpa only [oneNorm,one_mul,add_assoc] using e.top)
  rcases (abs_eq (abs_nonneg _)).mp h with h'|h' <;> rw [h']
  · exact hu
  exact opposite_of hu

theorem secondFull : (sliced p.z |p.v 1| 1 1 1).Nonempty :=
  exists_row (by norm_num) (by norm_num) (by norm_num) (abs_nonneg _)
    (by simpa only [oneNorm,one_mul,add_assoc] using e.phys.right)

theorem reduced (h : |c| = |p.v 0|) :
    (sliced p.z c (1-p.a) (1-p.b) (1-gainZ p)).Nonempty := by
  have hu := exists_row (sub_nonneg.mpr e.phys.a.2) (sub_nonneg.mpr e.phys.b.2)
    (sub_nonneg.mpr e.phys.g) (abs_nonneg (p.v 0)) (z := p.z) (by linarith only [e.phys.left])
  rcases (abs_eq (abs_nonneg _)).mp h with h'|h' <;> rw [h']
  · exact hu
  exact opposite_of hu

end Event
end StatePeaks.Proof.PlanarProof.Observation
