module

public import PeakReview.PlanarProof.LongFits
public import PeakReview.Proofs.PointGrid

/-! Enter the normalized sheets directly in the two long domains,
and via the outward point cell in the other two domains. -/

@[expose] public section
noncomputable section
namespace StatePeaks.Proof.PlanarProof
open Mesh Mesh.Normal
namespace Long
open Mesh.Dual Mesh.Dual.Directions

variable {i : Fin 32} {p : Later}

theorem Event.rows_ok (e : Event i p) :
    Satisfies (vec p) (sheet (small i) (situation i p)).rows := by
  have hz := e.zUnit
  have hv := e.vUnit
  have hx := e.xUnit
  simp only [sheet,okMore,okCons,okNil,and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e.obj,e.ratios_ok⟩,e.widths_ok⟩,e.input_ok⟩,e.range_ok⟩,
    ?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,e.prices_ok⟩,?_⟩,e.together_ok⟩,?_⟩,?_⟩,?_⟩
  · exact RayRows.proj_ok (e := vec p) (i := z) (j := g) (s := posBit i.val 2) rfl e.H.a e.H.a1 e.H.b e.H.b1 hz.lo hz.hi (hz.project _ _)
  · exact RayRows.proj_ok (e := vec p) (i := v) (j := r) (s := posBit i.val 1) rfl e.H.a e.H.a1 e.H.b e.H.b1 hv.lo hv.hi (hv.project _ _)
  · exact RayRows.proj_ok (e := vec p) (i := x) (j := s) (s := posBit i.val 0) rfl e.H.a e.H.a1 e.H.b e.H.b1 hx.lo hx.hi (hx.project _ _)
  · exact RayRows.area_ok (e := vec p) (i := v) (j := z) (s := posBit i.val 1 == posBit i.val 2) rfl hv.lo hv.hi hz.lo hz.hi e.evalD
  · exact RayRows.area_ok (e := vec p) (i := x) (j := v) (s := posBit i.val 0 == posBit i.val 1) rfl hx.lo hx.hi hv.lo hv.hi e.evalY
  · exact RayRows.area_ok (e := vec p) (i := x) (j := z) (s := posBit i.val 0 == posBit i.val 2) rfl hx.lo hx.hi hz.lo hz.hi e.evalE
  · exact (Middle.wide (e := vec p) (p := v) (q₀ := z) (d := (situation i p).D)
      (same := posBit i.val 1 == posBit i.val 2) rfl hv.lo hv.hi hz.lo hz.hi e.evalD).1
  · exact (Middle.wide (e := vec p) (p := x) (q₀ := z) (d := (situation i p).E)
      (same := posBit i.val 0 == posBit i.val 2) rfl hx.lo hx.hi hz.lo hz.hi e.evalE).1
  · exact (Middle.wide (e := vec p) (p := x) (q₀ := v) (d := (situation i p).Y)
      (same := posBit i.val 0 == posBit i.val 1) rfl hx.lo hx.hi hv.lo hv.hi e.evalY).1

theorem Event.reject (e : Event i p) (hc : Covered i) : False := by
  obtain ⟨j,hj⟩ := specified i.val (vec p 1) (vec p 2) (vec p 3)
  have he := hc j
  rw [hj] at he
  apply (he (allowed_which ..)).reject _ e.fits (max_hi _ _) e.rows_ok
  apply e.fits.proper rfl
  intro k hk
  unfold vec
  split <;> first | rfl | omega

end Long

def TerminalCover (i : Fin 32) :=
  letI : Decidable (middle i) := by unfold middle;infer_instance
  if middle i then Middle.StrongCovered i else Long.Covered i

theorem terminal_of_sheets (ha : ∀ i, TerminalCover i) : Claim.terminal := by
  intro d p hp
  obtain ⟨i,hi,hs,hv⟩ := termEntry d p hp
  have hc := ha i
  by_contra hn
  unfold TerminalCover at hc
  by_cases he : middle i
  · rw [ite_eq_left he] at hc
    obtain ⟨b,hb,_⟩ := (termLocal i p).1 _ ⟨Depth.pointSub hv,Depth.pointIn _ _,hs,hi.symm ▸ hp,hn⟩
    have ht := Middle.strong_clear he hc _ (Depth.pointSub hv) (fun j =>
      (mul_le_of_le_one_right (Depth.w_pos j).le (Depth.pointLength _ _ _)).trans
        ((Depth.w_cap j).trans (by decide)))
    rw [ht] at hb
    contradiction
  rw [ite_eq_right he] at hc
  have hd : i.val/8 = 0 ∨ i.val/8 = 3 := by unfold middle at he;omega
  exact Long.Event.reject ⟨hi.symm ▸ hp,hd,hs,hn⟩ hc

end StatePeaks.Proof.PlanarProof
