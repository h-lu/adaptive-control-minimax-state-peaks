module

public import PeakReview.PlanarProof.SignedCases.U0.Block00
public import PeakReview.PlanarProof.SignedCases.U0.Block01
public import PeakReview.PlanarProof.SignedCases.U0.Block02
public import PeakReview.PlanarProof.SignedCases.U0.Block03
public import PeakReview.PlanarProof.SignedCases.U0.Block04
public import PeakReview.PlanarProof.SignedCases.U0.Block05

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem u0_0_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 0) false 0 8) :=
  u0_0_0_0_8t

theorem u0_0_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 0) false 1 8) :=
  u0_0_0_1_8t

theorem u0_0_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 0) false 2 8) :=
  u0_0_0_2_8t

theorem u0_0_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 0) true 0 8) :=
  u0_0_1_0_8t

theorem u0_0_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 0) true 1 8) :=
  u0_0_1_1_8t

theorem u0_0_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 0) true 2 8) :=
  (Sheet.Clear.join 4 12313 (Sheet.Clear.join 21 22938 (Sheet.Clear.join 5 21299 u0_0_1_2_8tlll u0_0_1_2_8tllr) u0_0_1_2_8tlr) u0_0_1_2_8tr)

theorem u0_1_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 1) false 0 8) :=
  u0_1_0_0_8t

theorem u0_1_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 1) false 1 8) :=
  (Sheet.Clear.join 4 20194 u0_1_0_1_8tl u0_1_0_1_8tr)

theorem u0_1_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 1) false 2 8) :=
  u0_1_0_2_8t

theorem u0_1_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 1) true 0 8) :=
  u0_1_1_0_8t

theorem u0_1_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 1) true 1 8) :=
  u0_1_1_1_8t

theorem u0_1_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 1) true 2 8) :=
  u0_1_1_2_8t

theorem u0_2_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 2) false 0 8) :=
  u0_2_0_0_8t

theorem u0_2_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 2) false 1 8) :=
  u0_2_0_1_8t

theorem u0_2_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 2) false 2 8) :=
  u0_2_0_2_8t

theorem u0_2_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 2) true 0 8) :=
  u0_2_1_0_8t

theorem u0_2_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 2) true 1 8) :=
  u0_2_1_1_8t

theorem u0_2_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 2) true 2 8) :=
  u0_2_1_2_8t

theorem u0_5_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 5) false 0 8) :=
  u0_5_0_0_8t

theorem u0_5_0_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 5) false 1 8) :=
  (Sheet.Clear.join 5 21299 (Sheet.Clear.join 4 21158 (Sheet.Clear.join 4 13753 u0_5_0_1_8tlll u0_5_0_1_8tllr) u0_5_0_1_8tlr) u0_5_0_1_8tr)

theorem u0_5_0_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 5) false 2 8) :=
  u0_5_0_2_8t

theorem u0_5_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 5) true 0 8) :=
  u0_5_1_0_8t

theorem u0_5_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 5) true 1 8) :=
  (Sheet.Clear.join 5 19826 (Sheet.Clear.join 4 19630 (Sheet.Clear.join 5 12887 (Sheet.Clear.join 19 6553 (Sheet.Clear.join 4 12760 u0_5_1_1_8tlllll u0_5_1_1_8tllllr) u0_5_1_1_8tlllr) u0_5_1_1_8tllr) u0_5_1_1_8tlr) u0_5_1_1_8tr)

theorem u0_5_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 5) true 2 8) :=
  u0_5_1_2_8t

theorem u0_6_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 0 8) :=
  u0_6_0_0_8t

theorem u0_6_0_1_0 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 0) :=
  u0_6_0_1_0t

theorem u0_6_0_1_1 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 1) :=
  u0_6_0_1_1t

theorem u0_6_0_1_2 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 2) :=
  u0_6_0_1_2t

theorem u0_6_0_1_3 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 3) :=
  u0_6_0_1_3t

theorem u0_6_0_1_4 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 4) :=
  u0_6_0_1_4t

theorem u0_6_0_1_5 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 5) :=
  u0_6_0_1_5t

theorem u0_6_0_1_6 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 6) :=
  u0_6_0_1_6t

theorem u0_6_0_1_7 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 1 7) :=
  u0_6_0_1_7t

theorem u0_6_0_2_0 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 0) :=
  (Sheet.Clear.join 5 20194 u0_6_0_2_0tl u0_6_0_2_0tr)

theorem u0_6_0_2_1 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 1) :=
  u0_6_0_2_1t

theorem u0_6_0_2_2 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 2) :=
  u0_6_0_2_2t

theorem u0_6_0_2_3 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 3) :=
  u0_6_0_2_3t

theorem u0_6_0_2_4 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 4) :=
  u0_6_0_2_4t

theorem u0_6_0_2_5 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 5) :=
  u0_6_0_2_5t

theorem u0_6_0_2_6 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 6) :=
  u0_6_0_2_6t

theorem u0_6_0_2_7 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) false 2 7) :=
  u0_6_0_2_7t

theorem u0_6_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) true 0 8) :=
  u0_6_1_0_8t

theorem u0_6_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) true 1 8) :=
  u0_6_1_1_8t

theorem u0_6_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 6) true 2 8) :=
  u0_6_1_2_8t

theorem u0_7_0_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 0 8) :=
  u0_7_0_0_8t

theorem u0_7_0_1_0 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 0) :=
  (Sheet.Clear.join 5 20927 u0_7_0_1_0tl u0_7_0_1_0tr)

theorem u0_7_0_1_1 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 1) :=
  u0_7_0_1_1t

theorem u0_7_0_1_2 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 2) :=
  u0_7_0_1_2t

theorem u0_7_0_1_3 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 3) :=
  u0_7_0_1_3t

theorem u0_7_0_1_4 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 4) :=
  u0_7_0_1_4t

theorem u0_7_0_1_5 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 5) :=
  u0_7_0_1_5t

theorem u0_7_0_1_6 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 6) :=
  u0_7_0_1_6t

theorem u0_7_0_1_7 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 1 7) :=
  u0_7_0_1_7t

theorem u0_7_0_2_0 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 0) :=
  (Sheet.Clear.join 4 21299 u0_7_0_2_0tl u0_7_0_2_0tr)

theorem u0_7_0_2_1 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 1) :=
  u0_7_0_2_1t

theorem u0_7_0_2_2 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 2) :=
  u0_7_0_2_2t

theorem u0_7_0_2_3 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 3) :=
  u0_7_0_2_3t

theorem u0_7_0_2_4 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 4) :=
  u0_7_0_2_4t

theorem u0_7_0_2_5 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 5) :=
  u0_7_0_2_5t

theorem u0_7_0_2_6 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 6) :=
  u0_7_0_2_6t

theorem u0_7_0_2_7 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) false 2 7) :=
  u0_7_0_2_7t

theorem u0_7_1_0_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) true 0 8) :=
  u0_7_1_0_8t

theorem u0_7_1_1_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) true 1 8) :=
  (Sheet.Clear.join 5 15063 u0_7_1_1_8tl u0_7_1_1_8tr)

theorem u0_7_1_2_8 : Sheet.Closed (Observation.sheet (Observation.frame 0 7) true 2 8) :=
  u0_7_1_2_8t

theorem testu0 : Observation.Covered 0 := by
  intro j hj
  fin_cases j
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u0_0_0_0_8
    · exact u0_0_0_1_8
    · exact u0_0_0_2_8
    · exact absurd hr (by decide)
    · exact u0_0_1_0_8
    · exact u0_0_1_1_8
    · exact u0_0_1_2_8
    · exact absurd hr (by decide)
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u0_1_0_0_8
    · exact u0_1_0_1_8
    · exact u0_1_0_2_8
    · exact absurd hr (by decide)
    · exact u0_1_1_0_8
    · exact u0_1_1_1_8
    · exact u0_1_1_2_8
    · exact absurd hr (by decide)
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u0_2_0_0_8
    · exact u0_2_0_1_8
    · exact u0_2_0_2_8
    · exact absurd hr (by decide)
    · exact u0_2_1_0_8
    · exact u0_2_1_1_8
    · exact u0_2_1_2_8
    · exact absurd hr (by decide)
  · contradiction
  · contradiction
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u0_5_0_0_8
    · exact u0_5_0_1_8
    · exact u0_5_0_2_8
    · exact absurd hr (by decide)
    · exact u0_5_1_0_8
    · exact u0_5_1_1_8
    · exact u0_5_1_2_8
    · exact absurd hr (by decide)
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u0_6_0_0_8
    · intro n
      fin_cases n
      · exact u0_6_0_1_0
      · exact u0_6_0_1_1
      · exact u0_6_0_1_2
      · exact u0_6_0_1_3
      · exact u0_6_0_1_4
      · exact u0_6_0_1_5
      · exact u0_6_0_1_6
      · exact u0_6_0_1_7
    · intro n
      fin_cases n
      · exact u0_6_0_2_0
      · exact u0_6_0_2_1
      · exact u0_6_0_2_2
      · exact u0_6_0_2_3
      · exact u0_6_0_2_4
      · exact u0_6_0_2_5
      · exact u0_6_0_2_6
      · exact u0_6_0_2_7
    · exact absurd hr (by decide)
    · exact u0_6_1_0_8
    · exact u0_6_1_1_8
    · exact u0_6_1_2_8
    · exact absurd hr (by decide)
  · intro sg r hr
    cases sg <;> fin_cases r
    · exact u0_7_0_0_8
    · intro n
      fin_cases n
      · exact u0_7_0_1_0
      · exact u0_7_0_1_1
      · exact u0_7_0_1_2
      · exact u0_7_0_1_3
      · exact u0_7_0_1_4
      · exact u0_7_0_1_5
      · exact u0_7_0_1_6
      · exact u0_7_0_1_7
    · intro n
      fin_cases n
      · exact u0_7_0_2_0
      · exact u0_7_0_2_1
      · exact u0_7_0_2_2
      · exact u0_7_0_2_3
      · exact u0_7_0_2_4
      · exact u0_7_0_2_5
      · exact u0_7_0_2_6
      · exact u0_7_0_2_7
    · exact absurd hr (by decide)
    · exact u0_7_1_0_8
    · exact u0_7_1_1_8
    · exact u0_7_1_2_8
    · exact absurd hr (by decide)

end StatePeaks.Proof.PlanarProof.SignedCases
