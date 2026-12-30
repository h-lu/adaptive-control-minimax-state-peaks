module

public import PeakReview.Proofs.Edge16S110S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,143 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_13 1832 2125) (Block.part data7_14 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1832 2125 (by decide +kernel)) (Block.ok.part holds7_14 0 1175 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_12 2623 1334) (Block.part data7_13 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2623 1334 (by decide +kernel)) (Block.ok.part holds7_13 0 1832 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_11 3388 570) (Block.part data7_12 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3388 570 (by decide +kernel)) (Block.ok.part holds7_12 0 2623 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.part data7_11 182 3206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_11 182 3206 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 956 3001) (Block.part data7_11 0 182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 956 3001 (by decide +kernel)) (Block.ok.part holds7_11 0 182 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 1722 2235) (Block.part data7_10 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1722 2235 (by decide +kernel)) (Block.ok.part holds7_10 0 956 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_8 2604 1353) (Block.part data7_9 0 1722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2604 1353 (by decide +kernel)) (Block.ok.part holds7_9 0 1722 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_7 3350 608) (Block.part data7_8 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3350 608 (by decide +kernel)) (Block.ok.part holds7_8 0 2604 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_7 105 3245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 105 3245 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 1021 2936) (Block.part data7_7 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1021 2936 (by decide +kernel)) (Block.ok.part holds7_7 0 105 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 1867 2090) (Block.part data7_6 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1867 2090 (by decide +kernel)) (Block.ok.part holds7_6 0 1021 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 2659 1298) (Block.part data7_5 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2659 1298 (by decide +kernel)) (Block.ok.part holds7_5 0 1867 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 3589 369) (Block.part data7_4 0 2659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3589 369 (by decide +kernel)) (Block.ok.part holds7_4 0 2659 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_3 479 3110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 479 3110 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1316 2641) (Block.part data7_3 0 479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1316 2641 (by decide +kernel)) (Block.ok.part holds7_3 0 479 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2308 1649) (Block.part data7_2 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2308 1649 (by decide +kernel)) (Block.ok.part holds7_2 0 1316 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3180 777) (Block.part data7_1 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3180 777 (by decide +kernel)) (Block.ok.part holds7_1 0 2308 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3180)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3180 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_18 3695 189) data6_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3695 189 (by decide +kernel)) holds6_19)

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_17 3672 213) (Block.part data6_18 0 3695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3672 213 (by decide +kernel)) (Block.ok.part holds6_18 0 3695 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_16 3529 355) (Block.part data6_17 0 3672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3529 355 (by decide +kernel)) (Block.ok.part holds6_17 0 3672 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_15 3427 457) (Block.part data6_16 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3427 457 (by decide +kernel)) (Block.ok.part holds6_16 0 3529 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_14 3291 594) (Block.part data6_15 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3291 594 (by decide +kernel)) (Block.ok.part holds6_15 0 3427 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_13 3111 773) (Block.part data6_14 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3111 773 (by decide +kernel)) (Block.ok.part holds6_14 0 3291 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_12 2928 957) (Block.part data6_13 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2928 957 (by decide +kernel)) (Block.ok.part holds6_13 0 3111 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_11 2847 1037) (Block.part data6_12 0 2928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2847 1037 (by decide +kernel)) (Block.ok.part holds6_12 0 2928 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_10 2679 1205) (Block.part data6_11 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2679 1205 (by decide +kernel)) (Block.ok.part holds6_11 0 2847 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_9 2553 1332) (Block.part data6_10 0 2679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2553 1332 (by decide +kernel)) (Block.ok.part holds6_10 0 2679 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_8 2646 1238) (Block.part data6_9 0 2553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2646 1238 (by decide +kernel)) (Block.ok.part holds6_9 0 2553 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_7 2976 909) (Block.part data6_8 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2976 909 (by decide +kernel)) (Block.ok.part holds6_8 0 2646 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_6 3246 638) (Block.part data6_7 0 2976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3246 638 (by decide +kernel)) (Block.ok.part holds6_7 0 2976 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_5 3596 288) (Block.part data6_6 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3596 288 (by decide +kernel)) (Block.ok.part holds6_6 0 3246 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_5 51 3545)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 51 3545 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 178 3707) (Block.part data6_5 0 51))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 178 3707 (by decide +kernel)) (Block.ok.part holds6_5 0 51 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 306 3578) (Block.part data6_4 0 178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 306 3578 (by decide +kernel)) (Block.ok.part holds6_4 0 178 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 257 3628) (Block.part data6_3 0 306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 257 3628 (by decide +kernel)) (Block.ok.part holds6_3 0 306 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 94 3790) (Block.part data6_2 0 257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 94 3790 (by decide +kernel)) (Block.ok.part holds6_2 0 257 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 94 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 3144 762) data5_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3144 762 (by decide +kernel)) holds5_19)

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 2288 1618) (Block.part data5_18 0 3144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2288 1618 (by decide +kernel)) (Block.ok.part holds5_18 0 3144 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 1557 2349) (Block.part data5_17 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1557 2349 (by decide +kernel)) (Block.ok.part holds5_17 0 2288 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 888 3018) (Block.part data5_16 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 888 3018 (by decide +kernel)) (Block.ok.part holds5_16 0 1557 (by decide +kernel)))
