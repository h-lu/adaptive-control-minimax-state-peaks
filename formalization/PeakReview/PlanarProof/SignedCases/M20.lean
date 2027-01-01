module

public import PeakReview.PlanarProof.SignedCases.M20.Block00
public import PeakReview.PlanarProof.SignedCases.M20.Block01
public import PeakReview.PlanarProof.SignedCases.M20.Block02
public import PeakReview.PlanarProof.SignedCases.M20.Block03
public import PeakReview.PlanarProof.SignedCases.M20.Block04
public import PeakReview.PlanarProof.SignedCases.M20.Block05

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m20_0 : Sheet.Closed (Middle.strong (Directions.config 20 0)) :=
  m20_0t

theorem m20_1 : Sheet.Closed (Middle.strong (Directions.config 20 1)) :=
  (Sheet.Clear.join 4 14483 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 19516 (Sheet.Clear.join 5 11455 m20_1tllll m20_1tlllr) m20_1tllr) m20_1tlr) m20_1tr)

theorem m20_9 : Sheet.Closed (Middle.strong (Directions.config 20 9)) :=
  (Sheet.Clear.join 4 16711 (Sheet.Clear.join 5 16490 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 12038 (Sheet.Clear.join 4 12137 (Sheet.Clear.join 5 8788 (Sheet.Clear.join 4 8673 m20_9tlllllll m20_9tllllllr) (Sheet.Clear.join 20 3289 m20_9tlllllrl m20_9tlllllrr)) (Sheet.Clear.join 20 4815 (Sheet.Clear.join 20 3653 m20_9tllllrll m20_9tllllrlr) m20_9tllllrr)) (Sheet.Clear.join 20 4334 (Sheet.Clear.join 4 10449 m20_9tlllrll m20_9tlllrlr) (Sheet.Clear.join 4 11588 m20_9tlllrrl m20_9tlllrrr))) m20_9tllr) m20_9tlr) m20_9tr)

theorem m20_16 : Sheet.Closed (Middle.strong (Directions.config 20 16)) :=
  m20_16t

theorem m20_24 : Sheet.Closed (Middle.strong (Directions.config 20 24)) :=
  m20_24t

theorem m20_25 : Sheet.Closed (Middle.strong (Directions.config 20 25)) :=
  m20_25t

theorem m20_32 : Sheet.Closed (Middle.strong (Directions.config 20 32)) :=
  m20_32t

theorem m20_33 : Sheet.Closed (Middle.strong (Directions.config 20 33)) :=
  m20_33t

theorem m20_41 : Sheet.Closed (Middle.strong (Directions.config 20 41)) :=
  m20_41t

theorem m20_48 : Sheet.Closed (Middle.strong (Directions.config 20 48)) :=
  (Sheet.Clear.join 4 17138 (Sheet.Clear.join 5 19002 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 4416 (Sheet.Clear.join 5 10565 (Sheet.Clear.join 4 9838 m20_48tllllll m20_48tlllllr) (Sheet.Clear.join 4 10577 m20_48tllllrl m20_48tllllrr)) m20_48tlllr) m20_48tllr) m20_48tlr) m20_48tr)

theorem m20_56 : Sheet.Closed (Middle.strong (Directions.config 20 56)) :=
  (Sheet.Clear.join 5 17691 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 4 17697 (Sheet.Clear.join 5 11410 (Sheet.Clear.join 4 9562 m20_56tlllll (Sheet.Clear.join 20 3046 m20_56tllllrl m20_56tllllrr)) (Sheet.Clear.join 20 4088 m20_56tlllrl m20_56tlllrr)) (Sheet.Clear.join 20 4954 (Sheet.Clear.join 2 5680 m20_56tllrll m20_56tllrlr) m20_56tllrr)) m20_56tlr) m20_56tr)

theorem m20_57 : Sheet.Closed (Middle.strong (Directions.config 20 57)) :=
  (Sheet.Clear.join 5 11376 m20_57tl (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 5168 m20_57trll (Sheet.Clear.join 4 23921 m20_57trlrl (Sheet.Clear.join 5 17216 m20_57trlrrl m20_57trlrrr))) m20_57trr))

theorem testm20 : Middle.StrongCovered 20 := by
  intro j hj
  fin_cases j
  · exact m20_0
  · exact m20_1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_9
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_16
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_24
  · exact m20_25
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_32
  · exact m20_33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_41
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m20_56
  · exact m20_57
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
