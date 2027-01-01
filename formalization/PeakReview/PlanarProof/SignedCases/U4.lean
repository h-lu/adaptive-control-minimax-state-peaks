module

public import PeakReview.PlanarProof.SignedCases.U4.Block00
public import PeakReview.PlanarProof.SignedCases.U4.Block01
public import PeakReview.PlanarProof.SignedCases.U4.Block02

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem u4_0_0_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 0) false 3 8) :=
  u4_0_0_3_8t

theorem u4_0_1_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 0) true 3 8) :=
  u4_0_1_3_8t

theorem u4_1_0_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 1) false 3 8) :=
  u4_1_0_3_8t

theorem u4_1_1_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 1) true 3 8) :=
  u4_1_1_3_8t

theorem u4_2_0_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 2) false 3 8) :=
  u4_2_0_3_8t

theorem u4_2_1_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 2) true 3 8) :=
  u4_2_1_3_8t

theorem u4_5_0_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 5) false 3 8) :=
  (Sheet.Clear.join 4 21299 (Sheet.Clear.join 5 17968 (Sheet.Clear.join 4 13844 (Sheet.Clear.join 5 11679 u4_5_0_3_8tllll u4_5_0_3_8tlllr) u4_5_0_3_8tllr) u4_5_0_3_8tlr) u4_5_0_3_8tr)

theorem u4_5_1_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 5) true 3 8) :=
  (Sheet.Clear.join 5 21102 (Sheet.Clear.join 4 20985 (Sheet.Clear.join 5 13716 (Sheet.Clear.join 4 13640 (Sheet.Clear.join 5 8915 u4_5_1_3_8tlllll (Sheet.Clear.join 19 3277 (Sheet.Clear.join 19 1966 u4_5_1_3_8tllllrll (Sheet.Clear.join 4 8866 u4_5_1_3_8tllllrlrl u4_5_1_3_8tllllrlrr)) u4_5_1_3_8tllllrr)) u4_5_1_3_8tlllr) u4_5_1_3_8tllr) u4_5_1_3_8tlr) u4_5_1_3_8tr)

theorem u4_6_0_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 6) false 3 8) :=
  u4_6_0_3_8t

theorem u4_6_1_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 6) true 3 8) :=
  u4_6_1_3_8t

theorem u4_7_0_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 7) false 3 8) :=
  u4_7_0_3_8t

theorem u4_7_1_3_8 : Sheet.Closed (Observation.sheet (Observation.frame 4 7) true 3 8) :=
  (Sheet.Clear.join 5 14307 (Sheet.Clear.join 4 19488 u4_7_1_3_8tll u4_7_1_3_8tlr) u4_7_1_3_8tr)

theorem testu4 : Observation.Covered 4 := by
  intro j hj
  fin_cases j
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_0_0_3_8
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_0_1_3_8
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_1_0_3_8
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_1_1_3_8
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_2_0_3_8
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_2_1_3_8
  · contradiction
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_5_0_3_8
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_5_1_3_8
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_6_0_3_8
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_6_1_3_8
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_7_0_3_8
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · exact u4_7_1_3_8

end StatePeaks.Proof.PlanarProof.SignedCases
