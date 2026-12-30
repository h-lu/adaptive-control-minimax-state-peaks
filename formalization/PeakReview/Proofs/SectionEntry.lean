module

public import PeakReview.Proofs.WideRatio
public import PeakReview.Proofs.SectionLeaves

/-! For every admissible real section choose an enumerated simplex with the correct lower ratio and affine responses. -/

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

theorem wide_ready (d : Data z w) (hz : z.family = .wide) : ∃ b, Ready z w b := by
  have he := d.region
  rw [domain,hz] at he
  obtain ⟨hp,hr⟩ := he
  by_cases h : z.special = true
  · have h₀ : z.zone = 0 := by simp [SecKey.special] at h;exact h.2
    obtain ⟨hp',hs,ht,hu⟩ := split_ratio d hp (ratio d h₀ hr)
    obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩ := samples z
    have hl : sectionBases z = [first z,second z,third z,fourth z] := by simp [bases,hz,h]
    rcases le_total (3/4) (w.k-w.p) with h'|h'
    · refine ⟨first z,make_ready d (hp.trans d.q) (by rw [hl];exact List.mem_cons_self ..)
        ?_ (by simp [lowerOK,hp]) h₁⟩
      simp [feasible,diff,form_sub,form_scale,lp_form,lk_form,lc_form]
      constructor <;> linarith [d.k₁]
    have h₂' := hs h'
    rcases le_total (1/2) (w.k-w.p) with h''|h''
    · refine ⟨second z,make_ready d (hp.trans d.q) (by rw [hl];exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        ?_ (by simp [lowerOK,h₂']) h₂⟩
      simp [feasible,diff,form_sub,form_scale,lp_form,lk_form,lc_form]
      exact ⟨by linarith,by linarith,by linarith⟩
    have h₃' := ht h''
    rcases le_total (1/4) (w.k-w.p) with hv|hv
    · refine ⟨third z,make_ready d (hp.trans d.q) (by rw [hl];change third z ∈ _;simp)
        ?_ (by simp [lowerOK,h₃']) h₃⟩
      simp [feasible,diff,form_sub,form_scale,lp_form,lk_form,lc_form]
      exact ⟨by linarith,by linarith,by linarith [d.q]⟩
    have h₄' := hu hv
    refine ⟨fourth z,make_ready d (hp.trans d.q) (by rw [hl];change fourth z ∈ _;simp)
      ?_ (by simp [lowerOK,h₄']) h₄⟩
    simp [feasible,diff,form_sub,form_scale,lp_form,lk_form,lc_form]
    exact ⟨by linarith,by linarith [d.q]⟩
  exact ⟨basic z,basic_ready d (by simp [bases,hz,h]) hp⟩

theorem ready (d : Data z w) : ∃ b, Ready z w b := by
  cases hz : z.family with
  | capped => exact capped_ready d hz
  | large => exact ⟨large z,large_ready d hz⟩
  | full =>
    have hh := d.region
    rw [domain,hz] at hh
    exact ⟨basic z,basic_ready d (by simp [bases,hz]) hh⟩
  | wide => exact wide_ready d hz

end Base

theorem sectionEntry : Claim.sectionEntry := by
  intro z w h
  obtain ⟨_,hb⟩ := Base.ready (data h)
  exact hb.covers (data h)

theorem positive (ht : Claim.sectionTrees) : Claim.sectionPositive :=
  positive_of_trees sectionEntry ht

