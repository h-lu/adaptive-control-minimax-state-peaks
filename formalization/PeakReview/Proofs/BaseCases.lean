module

public import PeakReview.Proofs.BaseAnchors

/-! Closed base and response bounds for immediate choices and the basic delayed case. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Zone

open Poly

variable {z : SecKey} {w : SectionData} {b : SecBase} {i : Fin 2}
  {p q u : Vec 5} {C D : DomainCell 5} {L K : List LF} {f g lo hi : LF} {r : RowRange}

namespace Base

theorem feasible_union : feasible (L++K) p ↔ feasible L p ∧ feasible K p := by
  simp only [feasible,List.mem_append,or_imp,forall_and]

theorem initial (d : Data z w) : feasible (init z) w.base := by
  simp [feasible,init,form_sub,lk_form,lu_form,lp_form,lv_form,a_form,lc_form,
    d.u.2,d.v.2,d.a.1,d.a.2]

theorem standard (d : Data z w) (hp : w.p ≤ 1/2) : feasible (common z) w.base := by
  rw [common,feasible_union]
  refine ⟨initial d,?_⟩
  simp [feasible,form_sub,lc_form,form_scale,lp_form];linarith

theorem capped_ready (d : Data z w) (hz : z.family = .capped) : ∃ b, Ready z w b := by
  have he := d.region
  rw [domain,hz] at he
  obtain ⟨hp,hk,ht⟩ := he
  have hall (i : Fin 2) : w.response i ≤ w.total-2*w.p := by
    fin_cases i
    · exact (le_max_left _ _).trans ht
    exact (le_max_right _ _).trans ht
  rcases le_or_gt (w.h z) w.p with hs|hs
  · refine ⟨capped z false,by simp [bases,hz],?_,?_,?_,(samples z).2.2.1⟩
    · apply feasible_union.mpr
      refine ⟨standard d hp,?_⟩
      simp [feasible,form_sub,form_add,lk_form,lp_form,lc_form,height_form d,hk,hs]
    · intro i
      simp [capped,fitsRange,zero_form,form_sub,total_form,form_scale,lp_form,lim_form d,
        (d.cap i).1,hall i]
    simp [lowerOK,capped,d.q₀]
  have hm : z.orientation ≠ .mm := by
    intro hh
    have he := height_form d
    rw [height,hh,lv_form] at he
    exact hs.not_ge (he ▸ d.v.2)
  refine ⟨capped z true,by simp [bases,hz],?_,?_,?_,(samples z).2.2.2.1 hm⟩
  · apply feasible_union.mpr
    refine ⟨standard d hp,?_⟩
    simp [feasible,form_sub,form_add,lk_form,lp_form,lc_form,height_form d,hk,hs.le]
  · intro i
    refine ⟨by rw [show ((capped z true).ranges i).floor = 0 from rfl,zero_form]
               exact (d.cap i).1,?_,lim_form d i⟩
    change w.response i ≤ form (if true = true ∧ i = z.row then cap z i else lSum-hscale 2 lp) w.base
    split
    · rw [cap_form d];exact (d.cap i).2
    rw [form_sub,total_form,form_scale,lp_form];push_cast;exact hall i
  simp [lowerOK,capped,d.q₀]

theorem large_ready (d : Data z w) (hz : z.family = .large) : Ready z w (large z) := by
  have he := d.region
  rw [domain,hz] at he
  obtain ⟨hp,_,hk,ht,hs,_⟩ := he
  refine ⟨by simp [bases,hz],?_,?_,?_,(samples z).2.1⟩
  · apply feasible_union.mpr
    refine ⟨initial d,?_⟩
    simp [feasible,form_sub,form_add,lk_form,lc_form,height_form d,form_scale,lp_form,hk,ht]
  · intro i
    have hj := (d.cap (1-i)).2
    have hi : w.response i + w.response (1-i) = w.x+w.y := by
      fin_cases i
      · rfl
      exact add_comm w.y w.x
    simp only [large,fitsRange,form_sub,form_scale,form_add,lc_form,lp_form,cap_form d,lim_form d]
    push_cast
    exact ⟨by linarith,(d.cap i).2,trivial⟩
  simp [lowerOK,large];linarith

theorem make_ready (d : Data z w) (hp : w.p ≤ 1/2)
    {v : ℤ × ℤ} (hm : make z L v ∈ sectionBases z)
    (hr : feasible L w.base) (hl : lowerOK w v)
    (hu : ∃ u, strict (core (make z L v)) u) : Ready z w (make z L v) := by
  refine ⟨hm,feasible_union.mpr ⟨standard d hp,hr⟩,?_,hl,hu⟩
  intro i
  simp [make,fitsRange,zero_form,cap_form d,lim_form d,(d.cap i).1,(d.cap i).2]

theorem basic_ready (d : Data z w) (hm : basic z ∈ sectionBases z) (hp : w.p ≤ w.q) :
    Ready z w (basic z) :=
  make_ready d (hp.trans d.q) hm (by simp [feasible]) (by simp [lowerOK,hp]) (samples z).1

