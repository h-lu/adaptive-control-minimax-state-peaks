module

public import PeakReview.Proofs.OuterCuts

/-! Orient the split at k + p = 1 and transfer the choice to every subsequent descriptor. -/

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

def halves (k : Fin 3) : List LF :=
  if k = 0 then [0] else [lk+lp-lc,lc-lk-lp]

def Halved (q : Vec 5) (C : DomainCell 5) (k : Fin 3) :=
  k ≠ 0 → (holds C lc (lp+lk) ∧ form lc q < form (lp+lk) q) ∨
    (holds C (lp+lk) lc ∧ form (lp+lk) q < form lc q)

theorem Halved.mono {k : Fin 3} (h : Halved q C k) (hw : within D C) : Halved q D k :=
  fun hn => (h hn).imp (fun hh => ⟨hh.1.mono hw,hh.2⟩) (fun hh => ⟨hh.1.mono hw,hh.2⟩)

theorem halved {k : Fin 3} (h : BaseCell p q C)
    (hr : Refines [lc,lp+lk] p q) :
    ∃ f ∈ halves k, ∃ D, clipCell C f = some D ∧ BaseCell p q D ∧ Halved q D k := by
  by_cases hk : k = 0
  · obtain ⟨D,he,hd,_⟩ := h.cut (g := 0) (f := 0) le_rfl (fun h => (h rfl).elim)
    rw [sub_self] at he
    exact ⟨0,by simp [halves,hk],D,he,hd,fun hn => (hn hk).elim⟩
  have hc : form lc q ≠ form (lp+lk) q := by
    intro he
    have hne : (lc:LF) ≠ lp+lk := by
      intro he
      have := congrFun he 4
      norm_num [lp,lc,lk,atom] at this
    exact hne (hr.unique _ (by simp) _ (by simp) he)
  rcases hc.lt_or_gt with hq|hq
  · obtain ⟨D,he,hd,_,hl⟩ := h.ordered hr (by simp) (by simp) hq.le
    refine ⟨lp+lk-lc,?_,D,he,hd,fun _ => .inl ⟨hl,hq⟩⟩
    simp [halves,hk,add_comm lp lk]
  obtain ⟨D,he,hd,_,hl⟩ := h.ordered hr (by simp) (by simp) hq.le
  refine ⟨lc-(lp+lk),?_,D,he,hd,fun _ => .inr ⟨hl,hq⟩⟩
  simp [halves,hk,add_comm lp lk,sub_add_eq_sub_sub]

def leAt (C : DomainCell 5) (f g : LF) : Prop :=
  hdProd (g-f) (C.verts.foldl (· + ·) 0) ≥ 0

instance (C : DomainCell 5) (f g : LF) : Decidable (leAt C f g) :=
  inferInstanceAs (Decidable (hdProd (g-f) (C.verts.foldl (· + ·) 0) ≥ 0))

theorem leAt_iff (C : DomainCell 5) (f g : LF) :
    leAt C f g ↔ form f (center C) ≤ form g (center C) := by
  rw [←sub_nonneg,←form_sub,center,at_vertex]
  unfold leAt
  norm_cast

def short (C : DomainCell 5) : LF :=
  if leAt C lc (lp+lk) then hscale 2 lc else hscale 2 (lp+lk)

theorem short_value {k : Fin 3} (h : BaseCell w.base q C)
    (hh : Halved q C k) (hk : k ≠ 0) :
    form (short C) w.base = min 2 (2*(w.p+w.k)) := by
  have hp : form lc w.base = 1 := by rw [lc,at_atom];rfl
  have hv : form (lp+lk) w.base = w.p+w.k := by rw [form_add,lp,lk,at_atom,at_atom];rfl
  rcases hh hk with ⟨ha,hb⟩|⟨ha,hb⟩
  · have he := (leAt_iff ..).mpr (h.center_le ha)
    rw [short,ite_eq_left he,form_scale,hp,min_eq_left]
    · norm_num
    have ht := ha h.here
    rw [hp,hv] at ht;linarith
  have he := mt (leAt_iff ..).mp (h.center_lt ha hb).not_ge
  rw [short,ite_eq_right he,form_scale,hv,min_eq_right]
  · norm_num
  have ht := ha h.here
  rw [hp,hv] at ht;linarith

