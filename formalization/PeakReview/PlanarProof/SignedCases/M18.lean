module

public import PeakReview.PlanarProof.SignedCases.M18.Block00
public import PeakReview.PlanarProof.SignedCases.M18.Block01
public import PeakReview.PlanarProof.SignedCases.M18.Block02

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m18_0 : Sheet.Closed (Middle.strong (Directions.config 18 0)) :=
  m18_0t

theorem m18_2 : Sheet.Closed (Middle.strong (Directions.config 18 2)) :=
  m18_2t

theorem m18_10 : Sheet.Closed (Middle.strong (Directions.config 18 10)) :=
  (Sheet.Clear.join 5 20489 (Sheet.Clear.join 4 19027 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 4 11923 (Sheet.Clear.join 5 13444 (Sheet.Clear.join 4 8214 m18_10tllllll m18_10tlllllr) m18_10tllllr) m18_10tlllr) m18_10tllr) m18_10tlr) m18_10tr)

theorem m18_16 : Sheet.Closed (Middle.strong (Directions.config 18 16)) :=
  m18_16t

theorem m18_18 : Sheet.Closed (Middle.strong (Directions.config 18 18)) :=
  m18_18t

theorem m18_26 : Sheet.Closed (Middle.strong (Directions.config 18 26)) :=
  m18_26t

theorem m18_32 : Sheet.Closed (Middle.strong (Directions.config 18 32)) :=
  m18_32t

theorem m18_40 : Sheet.Closed (Middle.strong (Directions.config 18 40)) :=
  m18_40t

theorem m18_42 : Sheet.Closed (Middle.strong (Directions.config 18 42)) :=
  m18_42t

theorem m18_48 : Sheet.Closed (Middle.strong (Directions.config 18 48)) :=
  m18_48t

theorem m18_56 : Sheet.Closed (Middle.strong (Directions.config 18 56)) :=
  (Sheet.Clear.join 4 18772 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 11720 m18_56tlll m18_56tllr) m18_56tlr) (Sheet.Clear.join 5 16342 (Sheet.Clear.join 20 9221 m18_56trll m18_56trlr) m18_56trr))

theorem m18_58 : Sheet.Closed (Middle.strong (Directions.config 18 58)) :=
  (Sheet.Clear.join 20 9221 m18_58tl m18_58tr)

theorem testm18 : Middle.StrongCovered 18 := by
  intro j hj
  fin_cases j
  · exact m18_0
  · contradiction
  · exact m18_2
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_10
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_16
  · contradiction
  · exact m18_18
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_26
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_40
  · contradiction
  · exact m18_42
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m18_56
  · contradiction
  · exact m18_58
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
