module

public import PeakReview.Proofs.Chart

/-! Transfer the signed coordinates to the real section hypotheses and determine both ratio gaps. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

namespace Chart

variable {v : Chart} {g : ZoneFamily} {l : Fin 2} {r w : ℝ}

def caps (v : Chart) (l : Fin 2) :=
  ∀ i, v.data.response i ≤ if i = l then v.total-2*v.height else v.total

theorem zero (h : v.order = 0) : v.k*v.x ≤ v.y := by
  unfold order at h;split_ifs at h <;> first | assumption | contradiction
theorem one (h : v.order = 1) : 0 < v.y ∧ v.y ≤ v.k*v.x := by
  unfold order at h;split_ifs at h <;> first | contradiction | constructor <;> linarith
theorem two (h : v.order = 2) : v.y ≤ 0 := by
  unfold order at h;split_ifs at h <;> first | assumption | contradiction

theorem resp (v : Chart) : v.data.response 0 = v.x ∧ v.data.response 1 = |v.y| := ⟨rfl,rfl⟩

theorem Bounds.valid (h : Bounds v) (hk : 0 < v.k) (hc : v.caps l)
    (hr : Zone.domain (v.key g l) v.data) : sectionDomain (v.key g l) v.data := by
  apply Zone.Data.valid
  obtain ⟨ha,he⟩ := alpha h.u₀ g l
  refine ⟨h.p,h.p₁,hk,h.k₁,⟨h.u₀,h.u₁⟩,⟨abs_nonneg _,h.diff⟩,
    by rw [ha];exact ⟨abs_nonneg _,h.a⟩,?_,?_,?_,?_,h.s,h.q,hr⟩
  · intro i
    constructor
    · fin_cases i
      · exact h.x
      exact abs_nonneg _
    rw [SectionData.top,h_eq h.u₀]
    exact hc i
  · intro ho
    exact (zero ho).trans (le_abs_self _)
  · intro ho
    obtain ⟨hy,hl⟩ := one ho
    exact (abs_of_pos hy).le.trans hl
  rw [ha,he,beta hk]
  change v.p*((v.a*v.x-v.b*v.y)/v.p) = v.a*v.x-((v.key g l).ε:ℝ)*v.b*|v.y|
  rw [mul_div_cancel₀ _ h.p.ne',mul_comm _ v.b,mul_assoc v.b,eps]

theorem u_gap (v : Chart) : v.u ≤ |v.a|+v.diff := by
  unfold diff
  linarith only [le_abs_self v.a,neg_le_abs (v.a-v.u)]
theorem v_gap (h : 0 ≤ v.u) : v.diff ≤ |v.a|+v.u := by
  unfold diff;simpa [abs_of_nonneg h] using abs_sub v.a v.u

theorem rho (v : Chart) (hp : 0 < v.p) (hk : 0 < v.k) :
    v.X-v.Y/v.k = (v.k*v.x-v.y)/v.p/v.k := by
  unfold X Y;field_simp

theorem order_zero (h : Bounds v) (hk : 0 < v.k) (ho : v.order = 0) :
    v.X ≤ v.Y/v.k ∧ 0 ≤ v.X ∧ v.Y/v.k-v.X = v.η/v.k := by
  have hη : 0 ≤ v.η := div_nonneg (abs_nonneg _) h.p.le
  have he : v.Y/v.k-v.X = v.η/v.k := by
    rw [←neg_sub,rho v h.p hk,η,abs_of_nonpos (sub_nonpos.mpr (zero ho))]
    ring
  exact ⟨sub_nonneg.mp ((div_nonneg hη hk.le).trans he.ge),div_nonneg h.x h.p.le,he⟩

theorem order_one (h : Bounds v) (hk : 0 < v.k) (ho : v.order = 1) :
    v.Y/v.k ≤ v.X ∧ 0 ≤ v.Y/v.k ∧ v.X-v.Y/v.k = v.η/v.k := by
  obtain ⟨hy,hl⟩ := one ho
  have he := rho v h.p hk
  have ht := sub_nonneg.mpr hl
  exact ⟨sub_nonneg.mp ((div_nonneg (div_nonneg ht h.p.le) hk.le).trans he.ge),
    div_nonneg (div_nonneg hy.le h.p.le) hk.le,by rw [he,η,abs_of_nonneg ht]⟩

theorem order_two (h : Bounds v) (hk : 0 < v.k) (ho : v.order = 2) :
    0 ≤ v.X ∧ v.Y/v.k ≤ 0 ∧ v.X-v.Y/v.k = v.η/v.k := by
  have ht := sub_nonneg.mpr ((two ho).trans (mul_nonneg hk.le h.x))
  exact ⟨div_nonneg h.x h.p.le,div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (two ho) h.p.le) hk.le,
    by rw [rho v h.p hk,η,abs_of_nonneg ht]⟩

