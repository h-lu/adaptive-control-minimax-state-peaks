module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S014.Data

/-! Terminal root 16. The kernel checks every transition on 160,575 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 2232 863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 2232 863 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1395 837)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1395 837 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1395 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_2 2084 752)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 2084 752 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 662 1422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 662 1422 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 2180 656) (Block.part data11_2 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2180 656 (by decide +kernel)) (Block.ok.part holds11_2 0 662 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 1016 1164)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1016 1164 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 2455 380) (Block.part data11_1 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2455 380 (by decide +kernel)) (Block.ok.part holds11_1 0 1016 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1217 1238)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1217 1238 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1217)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1217 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.part data10_6 2909 932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 2909 932 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_6 1932 977)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1932 977 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_6 905 1027)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 905 1027 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_5 3436 404) (Block.part data10_6 0 905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3436 404 (by decide +kernel)) (Block.ok.part holds10_6 0 905 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_5 1867 1569)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1867 1569 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_5 161 1706)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 161 1706 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_4 2356 1484) (Block.part data10_5 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2356 1484 (by decide +kernel)) (Block.ok.part holds10_5 0 161 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_4 801 1555)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 801 1555 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_3 3079 761) (Block.part data10_4 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3079 761 (by decide +kernel)) (Block.ok.part holds10_4 0 801 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_3 1610 1469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1610 1469 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_3 177 1433)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 177 1433 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_2 2445 1395) (Block.part data10_3 0 177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2445 1395 (by decide +kernel)) (Block.ok.part holds10_3 0 177 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_2 818 1627)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 818 1627 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_1 3174 666) (Block.part data10_2 0 818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3174 666 (by decide +kernel)) (Block.ok.part holds10_2 0 818 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1874 1300)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1874 1300 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 499 1375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 499 1375 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2869 971) (Block.part data10_1 0 499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2869 971 (by decide +kernel)) (Block.ok.part holds10_1 0 499 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1487 1382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1487 1382 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1487 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_18 1440 2386)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_18 1440 2386 (by decide +kernel))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_17 2981 845) (Block.part data9_18 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2981 845 (by decide +kernel)) (Block.ok.part holds9_18 0 1440 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_17 349 2632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 349 2632 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_16 1591 2234) (Block.part data9_17 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1591 2234 (by decide +kernel)) (Block.ok.part holds9_17 0 349 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_15 2851 975) (Block.part data9_16 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2851 975 (by decide +kernel)) (Block.ok.part holds9_16 0 1591 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_15 298 2553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 298 2553 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_14 1518 2307) (Block.part data9_15 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1518 2307 (by decide +kernel)) (Block.ok.part holds9_15 0 298 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_13 2612 1214) (Block.part data9_14 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2612 1214 (by decide +kernel)) (Block.ok.part holds9_14 0 1518 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_12 3605 221) (Block.part data9_13 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3605 221 (by decide +kernel)) (Block.ok.part holds9_13 0 2612 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_12 807 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_12 807 2798 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 1862 1963) (Block.part data9_12 0 807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1862 1963 (by decide +kernel)) (Block.ok.part holds9_12 0 807 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_10 3007 819) (Block.part data9_11 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3007 819 (by decide +kernel)) (Block.ok.part holds9_11 0 1862 (by decide +kernel)))
