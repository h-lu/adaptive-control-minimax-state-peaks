module

public import PeakReview.Proofs.BaseHalves
public import PeakReview.Proofs.ProjectionBlend

/-! Affinely interpolate a selected descriptor. An outside breakpoint fixes the comparison on the entire closed interval. -/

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

def sample (p : Vec 5) (lo hi : LF) (t : ℝ) (G : LF → LF) : ℝ :=
  interp t (form (G lo) p) (form (G hi) p)

def mid (C : DomainCell 5) (lo hi : LF) : ℝ :=
  (form lo (center C)+form hi (center C))/2

theorem sample_const (p : Vec 5) (lo hi : LF) (t : ℝ) (f : LF) :
    sample p lo hi t (fun _ => f) = form f p := same _ _

theorem sample_sub (p : Vec 5) (lo hi : LF) (t : ℝ) (F G : LF → LF) :
    sample p lo hi t (fun x => F x-G x) = sample p lo hi t F-sample p lo hi t G := by
  simp only [sample,form_sub,interp];ring

theorem total_form (w : SectionData) : form lSum w.base = w.total := by
  rw [lSum,form_add,form_add,lc,lk,lp,at_atom,at_atom,at_atom];rfl

theorem Bracket.compare (h : Bracket C p k r lo hi) (hf : f ∈ breakpoints k r)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (form f (center C) < mid C lo hi ∧ form f p ≤ sample p lo hi t id) ∨
    (mid C lo hi < form f (center C) ∧ sample p lo hi t id ≤ form f p) := by
  simp only [sample,id,interp,mid]
  rcases h.outer f hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨by linarith [h.strict],by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h.order)]⟩
  exact .inr ⟨by linarith [h.strict],
    by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.order)]⟩

def bound (C : DomainCell 5) (lo hi a twice x : LF) : LF :=
  if leAt C twice (hscale 2 lSum-(lo+hi)) then a else lSum-x

theorem Bracket.minimum (h : Bracket C w.base k r lo hi) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : lSum-f ∈ breakpoints k r) (hg : g = hscale 2 f) :
    sample w.base lo hi t (bound C lo hi f g) =
      min (form f w.base) (w.total-sample w.base lo hi t id) := by
  subst g
  have he : leAt C (hscale 2 f) (hscale 2 lSum-(lo+hi)) ↔
      mid C lo hi ≤ form (lSum-f) (center C) := by
    rw [leAt_iff,form_sub,form_scale,form_scale,form_add,form_sub,mid]
    push_cast;constructor <;> intro <;> linarith
  rcases h.compare hf ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hn := mt he.mp h₁.not_ge
    rw [form_sub,total_form] at h₂
    rw [min_eq_right (by linarith)]
    simp only [sample,bound,ite_eq_right hn,form_sub,total_form,id,interp];ring
  rw [form_sub,total_form] at h₂
  rw [min_eq_left (by linarith)]
  simp only [sample,bound,ite_eq_left (he.mpr h₁.le),same]
