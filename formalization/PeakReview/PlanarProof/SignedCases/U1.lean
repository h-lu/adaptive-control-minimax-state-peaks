module

public import PeakReview.PlanarProof.SignedCases.U1.Block00
public import PeakReview.PlanarProof.SignedCases.U1.Block01

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem u1_0_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 0) false 0 8) :=
  u1_0_0_0_8t

theorem u1_0_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 0) false 1 8) :=
  u1_0_0_1_8t

theorem u1_0_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 0) false 2 8) :=
  u1_0_0_2_8t

theorem u1_0_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 0) true 0 8) :=
  (Sheet.Clear.join 4 11469 (Sheet.Clear.join 21 22938 u1_0_1_0_8tll u1_0_1_0_8tlr) u1_0_1_0_8tr)

theorem u1_0_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 0) true 1 8) :=
  u1_0_1_1_8t

theorem u1_0_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 0) true 2 8) :=
  (Sheet.Clear.join 21 22938 u1_0_1_2_8tl (Sheet.Clear.join 5 21299 u1_0_1_2_8trl u1_0_1_2_8trr))

theorem u1_2_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 2) false 0 8) :=
  u1_2_0_0_8t

theorem u1_2_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 2) false 1 8) :=
  u1_2_0_1_8t

theorem u1_2_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 2) false 2 8) :=
  u1_2_0_2_8t

theorem u1_2_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 2) true 0 8) :=
  u1_2_1_0_8t

theorem u1_2_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 2) true 1 8) :=
  u1_2_1_1_8t

theorem u1_2_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 2) true 2 8) :=
  u1_2_1_2_8t

theorem u1_4_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 4) false 0 8) :=
  u1_4_0_0_8t

theorem u1_4_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 4) false 1 8) :=
  u1_4_0_1_8t

theorem u1_4_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 4) false 2 8) :=
  u1_4_0_2_8t

theorem u1_4_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 4) true 0 8) :=
  u1_4_1_0_8t

theorem u1_4_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 4) true 1 8) :=
  u1_4_1_1_8t

theorem u1_4_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 4) true 2 8) :=
  u1_4_1_2_8t

theorem u1_6_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 6) false 0 8) :=
  u1_6_0_0_8t

theorem u1_6_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 6) false 1 8) :=
  u1_6_0_1_8t

theorem u1_6_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 6) false 2 8) :=
  u1_6_0_2_8t

theorem u1_6_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 6) true 0 8) :=
  u1_6_1_0_8t

theorem u1_6_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 6) true 1 8) :=
  u1_6_1_1_8t

theorem u1_6_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 1 6) true 2 8) :=
  u1_6_1_2_8t

theorem testu1 : Observation.Covered 1 := by
  intro j hj
  fin_cases j
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u1_0_0_0_8
    · exact u1_0_0_1_8
    · exact u1_0_0_2_8
    · exact absurd hr (by decide)
    · exact u1_0_1_0_8
    · exact u1_0_1_1_8
    · exact u1_0_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u1_2_0_0_8
    · exact u1_2_0_1_8
    · exact u1_2_0_2_8
    · exact absurd hr (by decide)
    · exact u1_2_1_0_8
    · exact u1_2_1_1_8
    · exact u1_2_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u1_4_0_0_8
    · exact u1_4_0_1_8
    · exact u1_4_0_2_8
    · exact absurd hr (by decide)
    · exact u1_4_1_0_8
    · exact u1_4_1_1_8
    · exact u1_4_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u1_6_0_0_8
    · exact u1_6_0_1_8
    · exact u1_6_0_2_8
    · exact absurd hr (by decide)
    · exact u1_6_1_0_8
    · exact u1_6_1_1_8
    · exact u1_6_1_2_8
    · exact absurd hr (by decide)
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
