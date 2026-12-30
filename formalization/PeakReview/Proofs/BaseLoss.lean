module

public import PeakReview.Proofs.BaseMinimum

/-! The loss descriptor on a closed interval, including a zero limit with no extra breakpoints. -/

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

variable {k : Fin 3} {t : ℝ}

def lbase := hscale 2 lc-lSum
def ltest (lo hi : LF) := hscale 2 (lk+lp-lc)+(lo+hi)

def charge (C : DomainCell 5) (lo hi limit x : LF) :=
  if leAt C (ltest lo hi) 0 then 0 else
    if leAt C (hscale 4 limit) (ltest lo hi) then hscale 2 limit else lk+lp-lc+x

theorem charge_zero (C : DomainCell 5) (lo hi x : LF) : charge C lo hi 0 x = 0 := by
  unfold charge
  split
  · rfl
  next h =>
    have h' : leAt C (hscale 4 0) (ltest lo hi) := by
      rw [leAt_iff,form_scale,zero_form,mul_zero]
      rw [leAt_iff,zero_form] at h
      exact le_of_not_ge h
    rw [ite_eq_left h'];ext;simp [hscale]

theorem base_form (w : SectionData) : form lbase w.base = 1-w.k-w.p := by
  rw [lbase,form_sub,total_form,form_scale,lc,at_atom]
  change ((2:ℤ):ℝ)*1-(1+w.k+w.p) = _
  push_cast;ring

theorem test_form (C : DomainCell 5) (lo hi : LF) :
    form (ltest lo hi) (center C) = 2*(mid C lo hi-form lbase (center C)) := by
  simp only [ltest,lbase,lSum,form_sub,form_add,form_scale,mid];push_cast;ring

theorem Bracket.loss (h : Bracket C w.base k r lo hi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hn : 0 ≤ form r.limit w.base) :
    sample w.base lo hi t (charge C lo hi r.limit) =
      max 0 (min (2*form r.limit w.base) (w.k+w.p-1+sample w.base lo hi t id)) := by
  by_cases hz : r.limit = 0
  · simp only [hz,sample,charge_zero,zero_form,same,mul_zero]
    exact (max_eq_left (min_le_left ..)).symm
  have h₀ := h.compare (f := lbase)
    ((mem_breakpoints ..).mpr (.inr (.inr (.inr ⟨hz,.inl rfl⟩)))) ht
  have h₁ := h.compare (f := lbase+hscale 2 r.limit)
    ((mem_breakpoints ..).mpr (.inr (.inr (.inr ⟨hz,.inr rfl⟩)))) ht
  simp only [form_add,form_scale,base_form] at h₀ h₁
  push_cast at h₁
  have he : leAt C (ltest lo hi) 0 ↔ mid C lo hi ≤ form lbase (center C) := by
    rw [leAt_iff,test_form,zero_form];constructor <;> intro <;> linarith
  have he' : leAt C (hscale 4 r.limit) (ltest lo hi) ↔
      form lbase (center C)+2*form r.limit (center C) ≤ mid C lo hi := by
    rw [leAt_iff,form_scale,test_form];push_cast;constructor <;> intro <;> linarith
  rcases h₀ with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hne := mt he.mp ha.not_ge
    rcases h₁ with ⟨hc,hd⟩|⟨hc,hd⟩
    · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
      simp only [sample,charge,ite_eq_right hne,ite_eq_left (he'.mpr hc.le),same,form_scale]
      push_cast;rfl
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    have hl : form (lk+lp-lc) w.base = w.k+w.p-1 := by
      rw [form_sub,form_add,lk,lp,lc,at_atom,at_atom,at_atom];rfl
    simp only [sample,charge,ite_eq_right hne,ite_eq_right (mt he'.mp hc.not_ge),
      form_add,hl,interp,id];ring
  rw [max_eq_left ((min_le_right ..).trans (by linarith))]
  simp only [sample,charge,ite_eq_left (he.mpr ha.le),zero_form,same]

