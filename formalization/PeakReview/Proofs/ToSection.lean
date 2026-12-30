module

public import PeakReview.Proofs.PickDomains

/-! Exact conversion of a switch with two nonzero regressor coordinates to the real section domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

def late (b : SwitchPair) : ZoneFamily :=
  if b.E b.i = single b.Z b.V b.i then .full else .wide

theorem late_count (b : SwitchPair) (v : Chart) :
    ((v.key (late b) (row b)).ν : ℝ) = b.ν := by
  rw [Chart.count,late,SwitchPair.ν]
  split <;> simp

theorem late_domain (h : b.valid) (hz : b.D ≤ ‖b.Z‖) (v : Chart) (hp : v.p = (chart b).p)
    (hq : v.q = (chart b).q)
    (hr : b.ν = 2 → 2+2*b.D < sectionRadius (v.key (late b) (row b)) v.data (row b)) :
    Zone.domain (v.key (late b) (row b)) v.data := by
  have hd : 0 < b.D := by linarith [h.1.1]
  have he : v.data.p ≤ v.data.q := by
    change v.p ≤ v.q
    rw [hp,hq];exact one_div_le_one_div_of_le hd hz
  rw [Zone.domain,show (v.key (late b) (row b)).family = late b from rfl]
  by_cases hh : b.E b.i = single b.Z b.V b.i
  · rw [show late b = .full from ite_eq_left hh]
    exact he
  have hf : late b = .wide := ite_eq_right hh
  have ht : 2+2/v.data.q = 2+2*b.D := by
    change 2+2/v.q = _
    rw [hq,show (chart b).q = 1/b.D from rfl]
    field_simp
  have hu := hr (show b.ν = 2 from ite_eq_right hh)
  rw [hf] at hu ⊢
  exact ⟨he,ht.trans_lt hu⟩

theorem choose (h : b.valid) (hk : 0 < (chart b).k) :
    ∃ g, sectionDomain (key b g) (chart b).data ∧ ((key b g).ν:ℝ) = b.ν := by
  have hv (g : ZoneFamily) := (bounds h).valid (g := g) hk (caps h)
  rcases h.1.2.2 with ⟨hz,ht,he⟩|⟨hz,_⟩
  · have hn : b.ν = 1 := ite_eq_left (congrFun he b.i)
    rcases ht with ht|⟨hz',hb,ht⟩
    · exact ⟨.large,hv _ (immediate_sum h hz ht),by rw [hn,key,Chart.count];simp⟩
    exact ⟨.capped,hv _ (immediate_cap h hz' hb ht),by rw [hn,key,Chart.count];simp⟩
  refine ⟨late b,hv _ (late_domain h hz _ rfl rfl ?_),late_count ..⟩
  intro hν
  change 2+2*b.D < sectionRadius (key b (late b)) (chart b).data (row b)
  rw [rad_eq h hk,at_row];exact threshold h hν

theorem toSection : Claim.toSection := by
  intro b h j hz
  have hk := k_pos h hz
  obtain ⟨g,hg,hν⟩ := choose h hk
  refine ⟨key b g,(chart b).data,hg,row_zero b,hν,rfl,rfl,rfl,rfl,abs_y h,?_,
    Chart.beta hk,abs_diff h,abs_s h,rad_eq h hk g 0,rad_eq h hk g 1,?_⟩
  · exact (Chart.alpha (bounds h).u₀ g (row b)).1.trans (abs_a b)
  exact fun a ha => ⟨loss_le h hk g a ha,gap_eq h hk hν a⟩

