module

public import PeakReview.Proofs.Edge16S072S007.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,390 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_7 3665 361) (Block.part data7_8 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3665 361 (by decide +kernel)) (Block.ok.part holds7_8 0 2624 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_7 464 3201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 464 3201 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 1206 2820) (Block.part data7_7 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1206 2820 (by decide +kernel)) (Block.ok.part holds7_7 0 464 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 2003 2023) (Block.part data7_6 0 1206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2003 2023 (by decide +kernel)) (Block.ok.part holds7_6 0 1206 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 2743 1283) (Block.part data7_5 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2743 1283 (by decide +kernel)) (Block.ok.part holds7_5 0 2003 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 3533 493) (Block.part data7_4 0 2743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3533 493 (by decide +kernel)) (Block.ok.part holds7_4 0 2743 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_3 416 3117)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 416 3117 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1244 2782) (Block.part data7_3 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1244 2782 (by decide +kernel)) (Block.ok.part holds7_3 0 416 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2085 1941) (Block.part data7_2 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2085 1941 (by decide +kernel)) (Block.ok.part holds7_2 0 1244 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2980 1046) (Block.part data7_1 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2980 1046 (by decide +kernel)) (Block.ok.part holds7_1 0 2085 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2980)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2980 (by decide +kernel))

theorem holds5_28 : Block.ok 16 data5_28 :=
  Block.pass (b := (Block.add (Block.part data6_31 2696 1239) data6_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 2696 1239 (by decide +kernel)) holds6_32)

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_30 1618 2316) (Block.part data6_31 0 2696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 1618 2316 (by decide +kernel)) (Block.ok.part holds6_31 0 2696 (by decide +kernel)))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_29 620 3315) (Block.part data6_30 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 620 3315 (by decide +kernel)) (Block.ok.part holds6_30 0 1618 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_27 3643 291) (Block.add data6_28 (Block.part data6_29 0 620)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 3643 291 (by decide +kernel)) (Block.ok.add holds6_28 (Block.ok.part holds6_29 0 620 (by decide +kernel))))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_26 2889 1046) (Block.part data6_27 0 3643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 2889 1046 (by decide +kernel)) (Block.ok.part holds6_27 0 3643 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_25 2104 1831) (Block.part data6_26 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2104 1831 (by decide +kernel)) (Block.ok.part holds6_26 0 2889 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_24 1396 2538) (Block.part data6_25 0 2104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 1396 2538 (by decide +kernel)) (Block.ok.part holds6_25 0 2104 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_23 671 3264) (Block.part data6_24 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 671 3264 (by decide +kernel)) (Block.ok.part holds6_24 0 1396 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_22 32 3903) (Block.part data6_23 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 32 3903 (by decide +kernel)) (Block.ok.part holds6_23 0 671 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_20 3416 519) (Block.add data6_21 (Block.part data6_22 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3416 519 (by decide +kernel)) (Block.ok.add holds6_21 (Block.ok.part holds6_22 0 32 (by decide +kernel))))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_19 2843 1092) (Block.part data6_20 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2843 1092 (by decide +kernel)) (Block.ok.part holds6_20 0 3416 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_18 2294 1640) (Block.part data6_19 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2294 1640 (by decide +kernel)) (Block.ok.part holds6_19 0 2843 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_17 1985 1950) (Block.part data6_18 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1985 1950 (by decide +kernel)) (Block.ok.part holds6_18 0 2294 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_16 1650 2285) (Block.part data6_17 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1650 2285 (by decide +kernel)) (Block.ok.part holds6_17 0 1985 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 1232 2702) (Block.part data6_16 0 1650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1232 2702 (by decide +kernel)) (Block.ok.part holds6_16 0 1650 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 742 3193) (Block.part data6_15 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 742 3193 (by decide +kernel)) (Block.ok.part holds6_15 0 1232 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 430 3505) (Block.part data6_14 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 430 3505 (by decide +kernel)) (Block.ok.part holds6_14 0 742 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 187 3747) (Block.part data6_13 0 430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 187 3747 (by decide +kernel)) (Block.ok.part holds6_13 0 430 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 3873 62) (Block.add data6_11 (Block.part data6_12 0 187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3873 62 (by decide +kernel)) (Block.ok.add holds6_11 (Block.ok.part holds6_12 0 187 (by decide +kernel))))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 3410 524) (Block.part data6_10 0 3873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3410 524 (by decide +kernel)) (Block.ok.part holds6_10 0 3873 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 2922 1013) (Block.part data6_9 0 3410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2922 1013 (by decide +kernel)) (Block.ok.part holds6_9 0 3410 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 2430 1505) (Block.part data6_8 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2430 1505 (by decide +kernel)) (Block.ok.part holds6_8 0 2922 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 1891 2043) (Block.part data6_7 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1891 2043 (by decide +kernel)) (Block.ok.part holds6_7 0 2430 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 1417 2518) (Block.part data6_6 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1417 2518 (by decide +kernel)) (Block.ok.part holds6_6 0 1891 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 1011 2924) (Block.part data6_5 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1011 2924 (by decide +kernel)) (Block.ok.part holds6_5 0 1417 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 616 3318) (Block.part data6_4 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 616 3318 (by decide +kernel)) (Block.ok.part holds6_4 0 1011 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 217 3718) (Block.part data6_3 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 217 3718 (by decide +kernel)) (Block.ok.part holds6_3 0 616 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 49 3886) (Block.part data6_2 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 49 3886 (by decide +kernel)) (Block.ok.part holds6_2 0 217 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 49 (by decide +kernel)))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_27 2477 1492) data5_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_27 2477 1492 (by decide +kernel)) holds5_28)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_26 1037 2933) (Block.part data5_27 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 1037 2933 (by decide +kernel)) (Block.ok.part holds5_27 0 2477 (by decide +kernel)))
