module

public import PeakReview.PlanarProof.SignedCases.M16.Block00
public import PeakReview.PlanarProof.SignedCases.M16.Block01
public import PeakReview.PlanarProof.SignedCases.M16.Block02
public import PeakReview.PlanarProof.SignedCases.M16.Block03
public import PeakReview.PlanarProof.SignedCases.M16.Block04
public import PeakReview.PlanarProof.SignedCases.M16.Block05
public import PeakReview.PlanarProof.SignedCases.M16.Block06
public import PeakReview.PlanarProof.SignedCases.M16.Block07
public import PeakReview.PlanarProof.SignedCases.M16.Block08
public import PeakReview.PlanarProof.SignedCases.M16.Block09

/-! All admissible direction and endpoint cases. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem m16_0 : Sheet.Closed (Middle.strong (Directions.config 16 0)) :=
  m16_0t

theorem m16_1 : Sheet.Closed (Middle.strong (Directions.config 16 1)) :=
  m16_1t

theorem m16_3 : Sheet.Closed (Middle.strong (Directions.config 16 3)) :=
  m16_3t

theorem m16_4 : Sheet.Closed (Middle.strong (Directions.config 16 4)) :=
  m16_4t

theorem m16_6 : Sheet.Closed (Middle.strong (Directions.config 16 6)) :=
  m16_6t

theorem m16_7 : Sheet.Closed (Middle.strong (Directions.config 16 7)) :=
  m16_7t

theorem m16_11 : Sheet.Closed (Middle.strong (Directions.config 16 11)) :=
  (Sheet.Clear.join 4 16839 (Sheet.Clear.join 5 18573 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 13558 (Sheet.Clear.join 20 3846 m16_11tlllll m16_11tllllr) m16_11tlllr) m16_11tllr) m16_11tlr) (Sheet.Clear.join 5 23921 m16_11trl m16_11trr))

theorem m16_15 : Sheet.Closed (Middle.strong (Directions.config 16 15)) :=
  (Sheet.Clear.join 4 20116 (Sheet.Clear.join 5 22375 (Sheet.Clear.join 5 14010 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 4472 m16_15tlllll m16_15tllllr) m16_15tlllr) m16_15tllr) m16_15tlr) (Sheet.Clear.join 5 18480 (Sheet.Clear.join 29 43639 m16_15trll m16_15trlr) m16_15trr))

theorem m16_20 : Sheet.Closed (Middle.strong (Directions.config 16 20)) :=
  m16_20t

theorem m16_22 : Sheet.Closed (Middle.strong (Directions.config 16 22)) :=
  (Sheet.Clear.join 4 18634 (Sheet.Clear.join 5 21134 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 4171 m16_22tllll m16_22tlllr) m16_22tllr) m16_22tlr) (Sheet.Clear.join 29 32392 (Sheet.Clear.join 29 23473 m16_22trll m16_22trlr) m16_22trr))

theorem m16_30 : Sheet.Closed (Middle.strong (Directions.config 16 30)) :=
  (Sheet.Clear.join 5 19724 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 4 18386 (Sheet.Clear.join 20 3967 m16_30tllll m16_30tlllr) (Sheet.Clear.join 20 4736 (Sheet.Clear.join 2 7234 m16_30tllrll (Sheet.Clear.join 20 2607 m16_30tllrlrl (Sheet.Clear.join 2 10437 m16_30tllrlrrl m16_30tllrlrrr))) (Sheet.Clear.join 2 8193 m16_30tllrrl m16_30tllrrr))) m16_30tlr) (Sheet.Clear.join 2 9882 m16_30trl (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 3933 m16_30trrll (Sheet.Clear.join 4 23921 m16_30trrlrl (Sheet.Clear.join 3 11960 m16_30trrlrrl (Sheet.Clear.join 20 5887 m16_30trrlrrrl (Sheet.Clear.join 2 12431 m16_30trrlrrrrl m16_30trrlrrrrr))))) m16_30trrr)))

theorem m16_31 : Sheet.Closed (Middle.strong (Directions.config 16 31)) :=
  (Sheet.Clear.join 4 23921 (Sheet.Clear.join 29 36080 m16_31tll m16_31tlr) m16_31tr)

theorem m16_32 : Sheet.Closed (Middle.strong (Directions.config 16 32)) :=
  m16_32t

theorem m16_33 : Sheet.Closed (Middle.strong (Directions.config 16 33)) :=
  (Sheet.Clear.join 4 20388 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 19926 m16_33tlll m16_33tllr) m16_33tlr) m16_33tr)

theorem m16_41 : Sheet.Closed (Middle.strong (Directions.config 16 41)) :=
  (Sheet.Clear.join 4 20341 (Sheet.Clear.join 5 22029 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 20 4316 (Sheet.Clear.join 4 12715 m16_41tlllll m16_41tllllr) (Sheet.Clear.join 5 16081 m16_41tlllrl m16_41tlllrr)) m16_41tllr) m16_41tlr) (Sheet.Clear.join 5 21986 (Sheet.Clear.join 29 39701 (Sheet.Clear.join 29 29105 m16_41trlll (Sheet.Clear.join 20 9329 m16_41trllrl m16_41trllrr)) m16_41trlr) (Sheet.Clear.join 2 21610 (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 34305 (Sheet.Clear.join 29 25319 m16_41trrllll m16_41trrlllr) m16_41trrllr) m16_41trrlr) m16_41trrr)))

theorem m16_43 : Sheet.Closed (Middle.strong (Directions.config 16 43)) :=
  (Sheet.Clear.join 4 23921 (Sheet.Clear.join 4 17462 m16_43tll m16_43tlr) (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 41425 m16_43trll m16_43trlr) m16_43trr))

theorem m16_48 : Sheet.Closed (Middle.strong (Directions.config 16 48)) :=
  (Sheet.Clear.join 29 31731 m16_48tl m16_48tr)

theorem m16_52 : Sheet.Closed (Middle.strong (Directions.config 16 52)) :=
  m16_52t

theorem m16_56 : Sheet.Closed (Middle.strong (Directions.config 16 56)) :=
  m16_56t

theorem m16_57 : Sheet.Closed (Middle.strong (Directions.config 16 57)) :=
  (Sheet.Clear.join 5 11445 m16_57tl (Sheet.Clear.join 20 9221 (Sheet.Clear.join 29 37731 m16_57trll m16_57trlr) m16_57trr))

theorem m16_59 : Sheet.Closed (Middle.strong (Directions.config 16 59)) :=
  m16_59t

theorem m16_60 : Sheet.Closed (Middle.strong (Directions.config 16 60)) :=
  (Sheet.Clear.join 5 14897 m16_60tl m16_60tr)

theorem m16_62 : Sheet.Closed (Middle.strong (Directions.config 16 62)) :=
  (Sheet.Clear.join 20 9221 (Sheet.Clear.join 5 14051 m16_62tll m16_62tlr) m16_62tr)

theorem m16_63 : Sheet.Closed (Middle.strong (Directions.config 16 63)) :=
  m16_63t

theorem testm16 : Middle.StrongCovered 16 := by
  intro j hj
  fin_cases j
  · exact m16_0
  · exact m16_1
  · contradiction
  · exact m16_3
  · exact m16_4
  · contradiction
  · exact m16_6
  · exact m16_7
  · contradiction
  · contradiction
  · contradiction
  · exact m16_11
  · contradiction
  · contradiction
  · contradiction
  · exact m16_15
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m16_20
  · contradiction
  · exact m16_22
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m16_30
  · exact m16_31
  · exact m16_32
  · exact m16_33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m16_41
  · contradiction
  · exact m16_43
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact m16_48
  · contradiction
  · contradiction
  · contradiction
  · exact m16_52
  · contradiction
  · contradiction
  · contradiction
  · exact m16_56
  · exact m16_57
  · contradiction
  · exact m16_59
  · exact m16_60
  · contradiction
  · exact m16_62
  · exact m16_63

end StatePeaks.Proof.PlanarProof.SignedCases
