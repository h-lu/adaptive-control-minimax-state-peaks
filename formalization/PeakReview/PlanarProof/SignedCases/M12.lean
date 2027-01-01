module

public import PeakReview.PlanarProof.SignedCases.M12.Block00
public import PeakReview.PlanarProof.SignedCases.M12.Block01
public import PeakReview.PlanarProof.SignedCases.M12.Block02
public import PeakReview.PlanarProof.SignedCases.M12.Block03
public import PeakReview.PlanarProof.SignedCases.M12.Block04
public import PeakReview.PlanarProof.SignedCases.M12.Block05
public import PeakReview.PlanarProof.SignedCases.M12.Block06

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m12_0 : Sheet.Closed (Middle.strong (Directions.config 12 0)) :=
  m12_0t

theorem m12_1 : Sheet.Closed (Middle.strong (Directions.config 12 1)) :=
  (Sheet.Clear.join 4 12176 m12_1tl m12_1tr)

theorem m12_9 : Sheet.Closed (Middle.strong (Directions.config 12 9)) :=
  (Sheet.Clear.join 4 14774 (Sheet.Clear.join 5 15345 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 4 9187 (Sheet.Clear.join 5 10216 m12_9tlllll m12_9tllllr) (Sheet.Clear.join 5 10266 (Sheet.Clear.join 20 4014 m12_9tlllrll m12_9tlllrlr) (Sheet.Clear.join 20 3622 m12_9tlllrrl (Sheet.Clear.join 2 26098 m12_9tlllrrrl m12_9tlllrrrr)))) m12_9tllr) m12_9tlr) (Sheet.Clear.join 5 16398 (Sheet.Clear.join 5 9330 m12_9trll m12_9trlr) m12_9trr))

theorem m12_16 : Sheet.Closed (Middle.strong (Directions.config 12 16)) :=
  m12_16t

theorem m12_24 : Sheet.Closed (Middle.strong (Directions.config 12 24)) :=
  (Sheet.Clear.join 5 16525 (Sheet.Clear.join 4 13041 m12_24tll (Sheet.Clear.join 4 20394 m12_24tlrl m12_24tlrr)) m12_24tr)

theorem m12_25 : Sheet.Closed (Middle.strong (Directions.config 12 25)) :=
  m12_25t

theorem m12_32 : Sheet.Closed (Middle.strong (Directions.config 12 32)) :=
  m12_32t

theorem m12_33 : Sheet.Closed (Middle.strong (Directions.config 12 33)) :=
  m12_33t

theorem m12_41 : Sheet.Closed (Middle.strong (Directions.config 12 41)) :=
  m12_41t

theorem m12_48 : Sheet.Closed (Middle.strong (Directions.config 12 48)) :=
  (Sheet.Clear.join 5 21544 (Sheet.Clear.join 4 17126 (Sheet.Clear.join 5 15083 (Sheet.Clear.join 5 11011 (Sheet.Clear.join 4 11259 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 8038 m12_48tlllllll m12_48tllllllr) m12_48tlllllr) m12_48tllllr) (Sheet.Clear.join 4 11526 m12_48tlllrl (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 41431 m12_48tlllrrll m12_48tlllrrlr) m12_48tlllrrr))) (Sheet.Clear.join 4 10668 m12_48tllrl (Sheet.Clear.join 2 11895 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 39385 m12_48tllrrlll m12_48tllrrllr) m12_48tllrrlr) (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 35171 m12_48tllrrrll (Sheet.Clear.join 20 3382 m12_48tllrrrlrl (Sheet.Clear.join 29 56658 (Sheet.Clear.join 20 4959 m12_48tllrrrlrrll m12_48tllrrrlrrlr) m12_48tllrrrlrrr))) m12_48tllrrrr)))) (Sheet.Clear.join 5 15727 m12_48tlrl (Sheet.Clear.join 2 9426 m12_48tlrrl (Sheet.Clear.join 4 21567 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 38606 m12_48tlrrrlll (Sheet.Clear.join 29 59165 (Sheet.Clear.join 20 3784 m12_48tlrrrllrll (Sheet.Clear.join 3 20808 (Sheet.Clear.join 29 44157 m12_48tlrrrllrlrll m12_48tlrrrllrlrlr) m12_48tlrrrllrlrr)) m12_48tlrrrllrr)) m12_48tlrrrlr) m12_48tlrrrr)))) m12_48tr)

theorem m12_56 : Sheet.Closed (Middle.strong (Directions.config 12 56)) :=
  (Sheet.Clear.join 5 17601 (Sheet.Clear.join 4 15112 m12_56tll (Sheet.Clear.join 2 6807 m12_56tlrl (Sheet.Clear.join 20 9221 (Sheet.Clear.join 3 11960 m12_56tlrrll (Sheet.Clear.join 20 3938 m12_56tlrrlrl (Sheet.Clear.join 4 22590 m12_56tlrrlrrl m12_56tlrrlrrr))) m12_56tlrrr))) (Sheet.Clear.join 4 21945 (Sheet.Clear.join 3 11960 m12_56trll (Sheet.Clear.join 20 9221 (Sheet.Clear.join 2 9446 m12_56trlrll m12_56trlrlr) m12_56trlrr)) (Sheet.Clear.join 2 8777 m12_56trrl m12_56trrr)))

theorem m12_57 : Sheet.Closed (Middle.strong (Directions.config 12 57)) :=
  (Sheet.Clear.join 5 11194 m12_57tl m12_57tr)

theorem testm12 : Middle.StrongCovered 12 := by
  intro j hj
  fin_cases j
  · exact m12_0
  · exact m12_1
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_9
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_16
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_24
  · exact m12_25
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_32
  · exact m12_33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_41
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m12_56
  · exact m12_57
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction

end StatePeaks.Proof.PlanarProof.SignedCases
