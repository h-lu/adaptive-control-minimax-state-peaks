module

public import PeakReview.Proofs.Edge16S110S010.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,527 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 3788 125) (Block.part data9_18 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3788 125 (by decide +kernel)) (Block.ok.part holds9_18 0 3066 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_17 750 3038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 750 3038 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_16 1511 2403) (Block.part data9_17 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1511 2403 (by decide +kernel)) (Block.ok.part holds9_17 0 750 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_15 2380 1533) (Block.part data9_16 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2380 1533 (by decide +kernel)) (Block.ok.part holds9_16 0 1511 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_14 3309 605) (Block.part data9_15 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3309 605 (by decide +kernel)) (Block.ok.part holds9_15 0 2380 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_14 351 2958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 351 2958 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 1240 2674) (Block.part data9_14 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1240 2674 (by decide +kernel)) (Block.ok.part holds9_14 0 351 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 2053 1860) (Block.part data9_13 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2053 1860 (by decide +kernel)) (Block.ok.part holds9_13 0 1240 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_11 2847 1067) (Block.part data9_12 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2847 1067 (by decide +kernel)) (Block.ok.part holds9_12 0 2053 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 3731 182) (Block.part data9_11 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3731 182 (by decide +kernel)) (Block.ok.part holds9_11 0 2847 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_10 790 2941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 790 2941 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 1955 1959) (Block.part data9_10 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1955 1959 (by decide +kernel)) (Block.ok.part holds9_10 0 790 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 3108 806) (Block.part data9_9 0 1955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3108 806 (by decide +kernel)) (Block.ok.part holds9_9 0 1955 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_8 221 2887)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 221 2887 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 1320 2593) (Block.part data9_8 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1320 2593 (by decide +kernel)) (Block.ok.part holds9_8 0 221 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2459 1455) (Block.part data9_7 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2459 1455 (by decide +kernel)) (Block.ok.part holds9_7 0 1320 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 3583 330) (Block.part data9_6 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3583 330 (by decide +kernel)) (Block.ok.part holds9_6 0 2459 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 752 2831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 752 2831 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1746 2168) (Block.part data9_5 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1746 2168 (by decide +kernel)) (Block.ok.part holds9_5 0 752 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 2718 1196) (Block.part data9_4 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2718 1196 (by decide +kernel)) (Block.ok.part holds9_4 0 1746 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3765 148) (Block.part data9_3 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3765 148 (by decide +kernel)) (Block.ok.part holds9_3 0 2718 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 830 2935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 830 2935 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1713 2201) (Block.part data9_2 0 830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1713 2201 (by decide +kernel)) (Block.ok.part holds9_2 0 830 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2744 1169) (Block.part data9_1 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2744 1169 (by decide +kernel)) (Block.ok.part holds9_1 0 1713 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2744 (by decide +kernel))

theorem holds7_39 : Block.ok 16 data7_39 :=
  Block.pass (b := (Block.part data8_36 272 3687)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_36 272 3687 (by decide +kernel))

theorem holds7_38 : Block.ok 16 data7_38 :=
  Block.pass (b := (Block.add (Block.part data8_35 616 3342) (Block.part data8_36 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_35 616 3342 (by decide +kernel)) (Block.ok.part holds8_36 0 272 (by decide +kernel)))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.add (Block.part data8_34 1118 2840) (Block.part data8_35 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_34 1118 2840 (by decide +kernel)) (Block.ok.part holds8_35 0 616 (by decide +kernel)))

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_33 1492 2466) (Block.part data8_34 0 1118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 1492 2466 (by decide +kernel)) (Block.ok.part holds8_34 0 1118 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_32 1786 2172) (Block.part data8_33 0 1492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 1786 2172 (by decide +kernel)) (Block.ok.part holds8_33 0 1492 (by decide +kernel)))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_31 2126 1832) (Block.part data8_32 0 1786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 2126 1832 (by decide +kernel)) (Block.ok.part holds8_32 0 1786 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_30 2544 1414) (Block.part data8_31 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 2544 1414 (by decide +kernel)) (Block.ok.part holds8_31 0 2126 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_29 2839 1119) (Block.part data8_30 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 2839 1119 (by decide +kernel)) (Block.ok.part holds8_30 0 2544 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_28 3129 829) (Block.part data8_29 0 2839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 3129 829 (by decide +kernel)) (Block.ok.part holds8_29 0 2839 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_27 3499 459) (Block.part data8_28 0 3129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 3499 459 (by decide +kernel)) (Block.ok.part holds8_28 0 3129 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_26 3683 275) (Block.part data8_27 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 3683 275 (by decide +kernel)) (Block.ok.part holds8_27 0 3499 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_25 3868 90) (Block.part data8_26 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 3868 90 (by decide +kernel)) (Block.ok.part holds8_26 0 3683 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.part data8_25 58 3810)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_25 58 3810 (by decide +kernel))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_24 188 3771) (Block.part data8_25 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 188 3771 (by decide +kernel)) (Block.ok.part holds8_25 0 58 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 358 3600) (Block.part data8_24 0 188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 358 3600 (by decide +kernel)) (Block.ok.part holds8_24 0 188 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 459 3499) (Block.part data8_23 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 459 3499 (by decide +kernel)) (Block.ok.part holds8_23 0 358 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 699 3259) (Block.part data8_22 0 459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 699 3259 (by decide +kernel)) (Block.ok.part holds8_22 0 459 (by decide +kernel)))
