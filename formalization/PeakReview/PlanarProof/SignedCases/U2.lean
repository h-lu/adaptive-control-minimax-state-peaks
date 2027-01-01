module

public import PeakReview.PlanarProof.SignedCases.U2.Block00
public import PeakReview.PlanarProof.SignedCases.U2.Block01

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem u2_0_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 0) false 0 8) :=
  u2_0_0_0_8t

theorem u2_0_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 0) false 1 8) :=
  u2_0_0_1_8t

theorem u2_0_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 0) false 2 8) :=
  u2_0_0_2_8t

theorem u2_0_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 0) true 0 8) :=
  (Sheet.Clear.join 21 22938 u2_0_1_0_8tl (Sheet.Clear.join 4 11469 (Sheet.Clear.join 5 21299 u2_0_1_0_8trll (Sheet.Clear.join 19 6553 u2_0_1_0_8trlrl u2_0_1_0_8trlrr)) u2_0_1_0_8trr))

theorem u2_0_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 0) true 1 8) :=
  u2_0_1_1_8t

theorem u2_0_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 0) true 2 8) :=
  (Sheet.Clear.join 4 11469 (Sheet.Clear.join 19 6553 u2_0_1_2_8tll u2_0_1_2_8tlr) u2_0_1_2_8tr)

theorem u2_2_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 2) false 0 8) :=
  u2_2_0_0_8t

theorem u2_2_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 2) false 1 8) :=
  u2_2_0_1_8t

theorem u2_2_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 2) false 2 8) :=
  u2_2_0_2_8t

theorem u2_2_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 2) true 0 8) :=
  u2_2_1_0_8t

theorem u2_2_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 2) true 1 8) :=
  u2_2_1_1_8t

theorem u2_2_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 2) true 2 8) :=
  u2_2_1_2_8t

theorem u2_4_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 4) false 0 8) :=
  u2_4_0_0_8t

theorem u2_4_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 4) false 1 8) :=
  u2_4_0_1_8t

theorem u2_4_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 4) false 2 8) :=
  u2_4_0_2_8t

theorem u2_4_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 4) true 0 8) :=
  u2_4_1_0_8t

theorem u2_4_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 4) true 1 8) :=
  u2_4_1_1_8t

theorem u2_4_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 4) true 2 8) :=
  u2_4_1_2_8t

theorem u2_6_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 6) false 0 8) :=
  (Sheet.Clear.join 4 19500 u2_6_0_0_8tl u2_6_0_0_8tr)

theorem u2_6_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 6) false 1 8) :=
  u2_6_0_1_8t

theorem u2_6_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 6) false 2 8) :=
  u2_6_0_2_8t

theorem u2_6_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 6) true 0 8) :=
  u2_6_1_0_8t

theorem u2_6_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 6) true 1 8) :=
  u2_6_1_1_8t

theorem u2_6_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 2 6) true 2 8) :=
  u2_6_1_2_8t

theorem testu2 : Observation.Covered 2 := by
  intro j hj
  fin_cases j
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u2_0_0_0_8
    · exact u2_0_0_1_8
    · exact u2_0_0_2_8
    · exact absurd hr (by decide)
    · exact u2_0_1_0_8
    · exact u2_0_1_1_8
    · exact u2_0_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u2_2_0_0_8
    · exact u2_2_0_1_8
    · exact u2_2_0_2_8
    · exact absurd hr (by decide)
    · exact u2_2_1_0_8
    · exact u2_2_1_1_8
    · exact u2_2_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u2_4_0_0_8
    · exact u2_4_0_1_8
    · exact u2_4_0_2_8
    · exact absurd hr (by decide)
    · exact u2_4_1_0_8
    · exact u2_4_1_1_8
    · exact u2_4_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u2_6_0_0_8
    · exact u2_6_0_1_8
    · exact u2_6_0_2_8
    · exact absurd hr (by decide)
    · exact u2_6_1_0_8
    · exact u2_6_1_1_8
    · exact u2_6_1_2_8
    · exact absurd hr (by decide)
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
