module

public import PeakReview.Proofs.SelectionRadius
public import PeakReview.Proofs.AllSections

/-! The selected physical rows give both early prediction bounds in the large regime. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Blocks

open Store

variable {r : Run} {v z f p g : Point} {m : Book} {M : Memory} {F : Rows 2}
  {k l t a b : ℕ} {large force : Bool} {i j : Fin 2} {D : ℝ}

theorem second_size (hs : Claim.sections) (hr : r.valid) (hl : r.large = true)
    (hu : r.untilState t (t+2)) : ‖r.x (t+2)‖ ≤ P r.D := by
  have hc := hu.2 (t+1) (by omega) (by omega)
  have hf := next_exact hr hu.1 (centered hc).2
  have ha := action hr hu.1.2.2
  obtain ⟨E,c,hp,he⟩ := at_pick hr hl hu.1
  apply next_size hr hc
  have ht := retained hr t
  rw [he] at ht
  rw [hf,trajectory,ha,he]
  exact (hs _ _ _ E hp c _ _ ht (hr.2.2 t)).2

theorem large_of_sections (hs : Claim.sections) : Claim.largeSelection := by
  intro r hr hl k t m v y
  exact ⟨at_pick hr hl t,retained hr _,action hr t.2.2,switch_first hr t,next_exact hr t,
    second_size hs hr hl⟩

theorem large_of_trees (ht : Claim.sectionTrees) : Claim.largeSelection :=
  large_of_sections (Pick.sections_of_trees ht)

