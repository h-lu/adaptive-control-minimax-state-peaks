module

public import PeakReview.PlanarProof.SignedCases.M14.Block00
public import PeakReview.PlanarProof.SignedCases.M14.Block01
public import PeakReview.PlanarProof.SignedCases.M14.Block02

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m14_0 : Sheet.Closed (Middle.strong (Directions.config 14 0)) :=
  m14_0t

theorem m14_4 : Sheet.Closed (Middle.strong (Directions.config 14 4)) :=
  m14_4t

theorem m14_8 : Sheet.Closed (Middle.strong (Directions.config 14 8)) :=
  m14_8t

theorem m14_12 : Sheet.Closed (Middle.strong (Directions.config 14 12)) :=
  m14_12t

theorem m14_20 : Sheet.Closed (Middle.strong (Directions.config 14 20)) :=
  m14_20t

theorem m14_28 : Sheet.Closed (Middle.strong (Directions.config 14 28)) :=
  (Sheet.Clear.join 5 15161 (Sheet.Clear.join 4 21355 (Sheet.Clear.join 4 14568 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 9718 (Sheet.Clear.join 4 10635 m14_28tllllll m14_28tlllllr) m14_28tllllr) m14_28tlllr) m14_28tllr) m14_28tlr) m14_28tr)

theorem m14_32 : Sheet.Closed (Middle.strong (Directions.config 14 32)) :=
  (Sheet.Clear.join 5 21074 (Sheet.Clear.join 4 11080 (Sheet.Clear.join 5 15384 m14_32tlll m14_32tllr) m14_32tlr) m14_32tr)

theorem m14_40 : Sheet.Closed (Middle.strong (Directions.config 14 40)) :=
  (Sheet.Clear.join 4 15180 (Sheet.Clear.join 5 14003 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 4 10248 (Sheet.Clear.join 5 10222 (Sheet.Clear.join 4 7308 (Sheet.Clear.join 4 5335 m14_40tlllllll m14_40tllllllr) m14_40tlllllr) m14_40tllllr) m14_40tlllr) m14_40tllr) m14_40tlr) m14_40tr)

theorem m14_48 : Sheet.Closed (Middle.strong (Directions.config 14 48)) :=
  m14_48t

theorem m14_52 : Sheet.Closed (Middle.strong (Directions.config 14 52)) :=
  m14_52t

theorem m14_56 : Sheet.Closed (Middle.strong (Directions.config 14 56)) :=
  m14_56t

theorem m14_60 : Sheet.Closed (Middle.strong (Directions.config 14 60)) :=
  m14_60t

theorem testm14 : Middle.StrongCovered 14 := by
  intro j hj
  fin_cases j
  · exact m14_0
  · contradiction
  · contradiction
  · contradiction
  · exact m14_4
  · contradiction
  · contradiction
  · contradiction
  · exact m14_8
  · contradiction
  · contradiction
  · contradiction
  · exact m14_12
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m14_20
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m14_28
  · contradiction
  · contradiction
  · contradiction
  · exact m14_32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m14_40
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m14_48
  · contradiction
  · contradiction
  · contradiction
  · exact m14_52
  · contradiction
  · contradiction
  · contradiction
  · exact m14_56
  · contradiction
  · contradiction
  · contradiction
  · exact m14_60
  · contradiction
  · contradiction
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
