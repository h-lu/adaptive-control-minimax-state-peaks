module

public import PeakReview.PlanarProof.SignedCases.M8.Block00
public import PeakReview.PlanarProof.SignedCases.M8.Block01
public import PeakReview.PlanarProof.SignedCases.M8.Block02
public import PeakReview.PlanarProof.SignedCases.M8.Block03
public import PeakReview.PlanarProof.SignedCases.M8.Block04
public import PeakReview.PlanarProof.SignedCases.M8.Block05
public import PeakReview.PlanarProof.SignedCases.M8.Block06
public import PeakReview.PlanarProof.SignedCases.M8.Block07
public import PeakReview.PlanarProof.SignedCases.M8.Block08
public import PeakReview.PlanarProof.SignedCases.M8.Block09
public import PeakReview.PlanarProof.SignedCases.M8.Block10
public import PeakReview.PlanarProof.SignedCases.M8.Block11

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m8_0 : Sheet.Closed (Middle.strong (Directions.config 8 0)) :=
  m8_0t

theorem m8_1 : Sheet.Closed (Middle.strong (Directions.config 8 1)) :=
  (Sheet.Clear.join 5 23563 m8_1tl m8_1tr)

theorem m8_3 : Sheet.Closed (Middle.strong (Directions.config 8 3)) :=
  (Sheet.Clear.join 4 18175 (Sheet.Clear.join 5 20114 m8_3tll m8_3tlr) m8_3tr)

theorem m8_4 : Sheet.Closed (Middle.strong (Directions.config 8 4)) :=
  m8_4t

theorem m8_6 : Sheet.Closed (Middle.strong (Directions.config 8 6)) :=
  m8_6t

theorem m8_7 : Sheet.Closed (Middle.strong (Directions.config 8 7)) :=
  m8_7t

theorem m8_11 : Sheet.Closed (Middle.strong (Directions.config 8 11)) :=
  (Sheet.Clear.join 4 18587 (Sheet.Clear.join 5 21228 (Sheet.Clear.join 4 10506 (Sheet.Clear.join 5 13406 (Sheet.Clear.join 5 9280 m8_11tlllll m8_11tllllr) m8_11tlllr) (Sheet.Clear.join 5 15496 (Sheet.Clear.join 5 11312 m8_11tllrll m8_11tllrlr) m8_11tllrr)) m8_11tlr) (Sheet.Clear.join 5 23921 m8_11trl m8_11trr))

theorem m8_15 : Sheet.Closed (Middle.strong (Directions.config 8 15)) :=
  (Sheet.Clear.join 4 18242 (Sheet.Clear.join 5 18982 (Sheet.Clear.join 4 13317 m8_15tlll m8_15tllr) m8_15tlr) (Sheet.Clear.join 5 15813 m8_15trl m8_15trr))

theorem m8_20 : Sheet.Closed (Middle.strong (Directions.config 8 20)) :=
  (Sheet.Clear.join 5 23921 (Sheet.Clear.join 5 17462 m8_20tll m8_20tlr) (Sheet.Clear.join 4 21245 m8_20trl (Sheet.Clear.join 2 11960 m8_20trrl (Sheet.Clear.join 29 31731 m8_20trrrl m8_20trrrr))))

theorem m8_22 : Sheet.Closed (Middle.strong (Directions.config 8 22)) :=
  (Sheet.Clear.join 5 19844 (Sheet.Clear.join 4 19707 (Sheet.Clear.join 5 14486 m8_22tlll m8_22tllr) m8_22tlr) (Sheet.Clear.join 4 20385 m8_22trl (Sheet.Clear.join 2 11960 m8_22trrl (Sheet.Clear.join 3 20808 (Sheet.Clear.join 29 31731 (Sheet.Clear.join 29 23440 m8_22trrrlll (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 6301 m8_22trrrllrll (Sheet.Clear.join 1 20808 m8_22trrrllrlrl m8_22trrrllrlrr)) m8_22trrrllrr)) m8_22trrrlr) m8_22trrrr))))

theorem m8_30 : Sheet.Closed (Middle.strong (Directions.config 8 30)) :=
  (Sheet.Clear.join 5 19685 (Sheet.Clear.join 4 20685 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 11539 m8_30tllll (Sheet.Clear.join 2 9472 m8_30tlllrl m8_30tlllrr)) m8_30tllr) (Sheet.Clear.join 2 6598 m8_30tlrl (Sheet.Clear.join 2 10084 (Sheet.Clear.join 5 14370 m8_30tlrrll (Sheet.Clear.join 20 9221 (Sheet.Clear.join 3 11960 m8_30tlrrlrll m8_30tlrrlrlr) m8_30tlrrlrr)) m8_30tlrrr))) (Sheet.Clear.join 2 10372 (Sheet.Clear.join 3 11960 m8_30trll (Sheet.Clear.join 4 23297 m8_30trlrl (Sheet.Clear.join 2 7572 m8_30trlrrl m8_30trlrrr))) (Sheet.Clear.join 3 11960 m8_30trrl (Sheet.Clear.join 4 23921 m8_30trrrl (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 31753 m8_30trrrrll (Sheet.Clear.join 29 54163 (Sheet.Clear.join 20 5738 m8_30trrrrlrll (Sheet.Clear.join 5 26302 m8_30trrrrlrlrl m8_30trrrrlrlrr)) m8_30trrrrlrr)) m8_30trrrrr)))))

theorem m8_31 : Sheet.Closed (Middle.strong (Directions.config 8 31)) :=
  (Sheet.Clear.join 4 23921 m8_31tl m8_31tr)

theorem m8_32 : Sheet.Closed (Middle.strong (Directions.config 8 32)) :=
  m8_32t

theorem m8_33 : Sheet.Closed (Middle.strong (Directions.config 8 33)) :=
  (Sheet.Clear.join 5 20896 (Sheet.Clear.join 4 13023 m8_33tll m8_33tlr) m8_33tr)

theorem m8_41 : Sheet.Closed (Middle.strong (Directions.config 8 41)) :=
  (Sheet.Clear.join 5 20349 (Sheet.Clear.join 4 18444 (Sheet.Clear.join 5 14855 (Sheet.Clear.join 4 13464 m8_41tllll (Sheet.Clear.join 2 22109 m8_41tlllrl m8_41tlllrr)) m8_41tllr) (Sheet.Clear.join 5 14855 m8_41tlrl (Sheet.Clear.join 2 20808 (Sheet.Clear.join 4 28317 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 1 7721 m8_41tlrrllll m8_41tlrrlllr) m8_41tlrrllr) m8_41tlrrlr) m8_41tlrrr))) (Sheet.Clear.join 4 22465 m8_41trl (Sheet.Clear.join 2 20808 (Sheet.Clear.join 29 31731 (Sheet.Clear.join 29 23440 m8_41trrlll (Sheet.Clear.join 20 9221 m8_41trrllrl m8_41trrllrr)) m8_41trrlr) m8_41trrr)))

theorem m8_43 : Sheet.Closed (Middle.strong (Directions.config 8 43)) :=
  (Sheet.Clear.join 4 23921 (Sheet.Clear.join 4 17462 (Sheet.Clear.join 5 12866 m8_43tlll m8_43tllr) (Sheet.Clear.join 5 20818 (Sheet.Clear.join 5 15197 m8_43tlrll m8_43tlrlr) m8_43tlrr)) (Sheet.Clear.join 5 23921 (Sheet.Clear.join 2 20808 (Sheet.Clear.join 5 17462 m8_43trlll (Sheet.Clear.join 29 33038 m8_43trllrl m8_43trllrr)) m8_43trlr) m8_43trr))

theorem m8_48 : Sheet.Closed (Middle.strong (Directions.config 8 48)) :=
  (Sheet.Clear.join 5 22696 (Sheet.Clear.join 4 16085 m8_48tll m8_48tlr) m8_48tr)

theorem m8_52 : Sheet.Closed (Middle.strong (Directions.config 8 52)) :=
  (Sheet.Clear.join 5 22993 (Sheet.Clear.join 4 23921 m8_52tll m8_52tlr) m8_52tr)

theorem m8_56 : Sheet.Closed (Middle.strong (Directions.config 8 56)) :=
  (Sheet.Clear.join 4 21381 m8_56tl m8_56tr)

theorem m8_57 : Sheet.Closed (Middle.strong (Directions.config 8 57)) :=
  (Sheet.Clear.join 5 14845 m8_57tl m8_57tr)

theorem m8_59 : Sheet.Closed (Middle.strong (Directions.config 8 59)) :=
  m8_59t

theorem m8_60 : Sheet.Closed (Middle.strong (Directions.config 8 60)) :=
  (Sheet.Clear.join 5 18488 m8_60tl m8_60tr)

theorem m8_62 : Sheet.Closed (Middle.strong (Directions.config 8 62)) :=
  (Sheet.Clear.join 5 16114 m8_62tl m8_62tr)

theorem m8_63 : Sheet.Closed (Middle.strong (Directions.config 8 63)) :=
  m8_63t

theorem testm8 : Middle.StrongCovered 8 := by
  intro j hj
  fin_cases j
  · exact m8_0
  · exact m8_1
  · contradiction
  · exact m8_3
  · exact m8_4
  · contradiction
  · exact m8_6
  · exact m8_7
  · contradiction
  · contradiction
  · contradiction
  · exact m8_11
  · contradiction
  · contradiction
  · contradiction
  · exact m8_15
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m8_20
  · contradiction
  · exact m8_22
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m8_30
  · exact m8_31
  · exact m8_32
  · exact m8_33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m8_41
  · contradiction
  · exact m8_43
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m8_48
  · contradiction
  · contradiction
  · contradiction
  · exact m8_52
  · contradiction
  · contradiction
  · contradiction
  · exact m8_56
  · exact m8_57
  · contradiction
  · exact m8_59
  · exact m8_60
  · contradiction
  · exact m8_62
  · exact m8_63

end StatePeaks.Proof.PlanarProof.SignedCases
