module

public import PeakReview.Proofs.Edge16S037.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,327 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_15 2277 1605) (Block.part data24_16 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 2277 1605 (by decide +kernel)) (Block.ok.part holds24_16 0 1953 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 2558 1323) (Block.part data24_15 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 2558 1323 (by decide +kernel)) (Block.ok.part holds24_15 0 2277 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 3084 798) (Block.part data24_14 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3084 798 (by decide +kernel)) (Block.ok.part holds24_14 0 2558 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 3703 178) (Block.part data24_13 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3703 178 (by decide +kernel)) (Block.ok.part holds24_13 0 3084 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.part data24_12 373 3330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_12 373 3330 (by decide +kernel))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_11 943 2939) (Block.part data24_12 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 943 2939 (by decide +kernel)) (Block.ok.part holds24_12 0 373 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 1325 2557) (Block.part data24_11 0 943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1325 2557 (by decide +kernel)) (Block.ok.part holds24_11 0 943 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 1710 2171) (Block.part data24_10 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 1710 2171 (by decide +kernel)) (Block.ok.part holds24_10 0 1325 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 2201 1681) (Block.part data24_9 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2201 1681 (by decide +kernel)) (Block.ok.part holds24_9 0 1710 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 2693 1188) (Block.part data24_8 0 2201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2693 1188 (by decide +kernel)) (Block.ok.part holds24_8 0 2201 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 3067 815) (Block.part data24_7 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3067 815 (by decide +kernel)) (Block.ok.part holds24_7 0 2693 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 3307 575) (Block.part data24_6 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3307 575 (by decide +kernel)) (Block.ok.part holds24_6 0 3067 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 3347 534) (Block.part data24_5 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3347 534 (by decide +kernel)) (Block.ok.part holds24_5 0 3307 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 3392 490) (Block.part data24_4 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3392 490 (by decide +kernel)) (Block.ok.part holds24_4 0 3347 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3480 401) (Block.part data24_3 0 3392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3480 401 (by decide +kernel)) (Block.ok.part holds24_3 0 3392 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3509 373) (Block.part data24_2 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3509 373 (by decide +kernel)) (Block.ok.part holds24_2 0 3480 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3599 282) (Block.part data24_1 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3599 282 (by decide +kernel)) (Block.ok.part holds24_1 0 3509 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3599)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3599 (by decide +kernel))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.part data23_26 442 3536)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_26 442 3536 (by decide +kernel))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_25 951 3026) (Block.part data23_26 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 951 3026 (by decide +kernel)) (Block.ok.part holds23_26 0 442 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_24 1452 2525) (Block.part data23_25 0 951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1452 2525 (by decide +kernel)) (Block.ok.part holds23_25 0 951 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_23 1745 2232) (Block.part data23_24 0 1452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1745 2232 (by decide +kernel)) (Block.ok.part holds23_24 0 1452 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_22 2137 1840) (Block.part data23_23 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2137 1840 (by decide +kernel)) (Block.ok.part holds23_23 0 1745 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_21 2461 1516) (Block.part data23_22 0 2137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2461 1516 (by decide +kernel)) (Block.ok.part holds23_22 0 2137 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_20 2746 1231) (Block.part data23_21 0 2461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2746 1231 (by decide +kernel)) (Block.ok.part holds23_21 0 2461 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_19 2933 1044) (Block.part data23_20 0 2746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2933 1044 (by decide +kernel)) (Block.ok.part holds23_20 0 2746 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_18 3221 756) (Block.part data23_19 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3221 756 (by decide +kernel)) (Block.ok.part holds23_19 0 2933 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_17 3445 532) (Block.part data23_18 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3445 532 (by decide +kernel)) (Block.ok.part holds23_18 0 3221 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_16 3686 291) (Block.part data23_17 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3686 291 (by decide +kernel)) (Block.ok.part holds23_17 0 3445 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_15 3757 220) (Block.part data23_16 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3757 220 (by decide +kernel)) (Block.ok.part holds23_16 0 3686 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_14 3767 210) (Block.part data23_15 0 3757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3767 210 (by decide +kernel)) (Block.ok.part holds23_15 0 3757 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 3724 253) (Block.part data23_14 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3724 253 (by decide +kernel)) (Block.ok.part holds23_14 0 3767 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 3617 360) (Block.part data23_13 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3617 360 (by decide +kernel)) (Block.ok.part holds23_13 0 3724 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 3685 292) (Block.part data23_12 0 3617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3685 292 (by decide +kernel)) (Block.ok.part holds23_12 0 3617 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.part data23_11 6 3679)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 6 3679 (by decide +kernel))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 419 3558) (Block.part data23_11 0 6))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 419 3558 (by decide +kernel)) (Block.ok.part holds23_11 0 6 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 847 3130) (Block.part data23_10 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 847 3130 (by decide +kernel)) (Block.ok.part holds23_10 0 419 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 1150 2827) (Block.part data23_9 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1150 2827 (by decide +kernel)) (Block.ok.part holds23_9 0 847 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 1437 2540) (Block.part data23_8 0 1150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1437 2540 (by decide +kernel)) (Block.ok.part holds23_8 0 1150 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1575 2402) (Block.part data23_7 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1575 2402 (by decide +kernel)) (Block.ok.part holds23_7 0 1437 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1648 2329) (Block.part data23_6 0 1575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1648 2329 (by decide +kernel)) (Block.ok.part holds23_6 0 1575 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1851 2126) (Block.part data23_5 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1851 2126 (by decide +kernel)) (Block.ok.part holds23_5 0 1648 (by decide +kernel)))
