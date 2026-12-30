module

public import PeakReview.Proofs.Edge20S012.Part00055

/-! Terminal root 20. The kernel checks every transition on 163,318 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 1409 2520) (Block.part data11_14 0 865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1409 2520 (by decide +kernel)) (Block.ok.part holds11_14 0 865 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 2017 1912) (Block.part data11_13 0 1409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 2017 1912 (by decide +kernel)) (Block.ok.part holds11_13 0 1409 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 2441 1488) (Block.part data11_12 0 2017))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2441 1488 (by decide +kernel)) (Block.ok.part holds11_12 0 2017 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 2658 1272) (Block.part data11_11 0 2441))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2658 1272 (by decide +kernel)) (Block.ok.part holds11_11 0 2441 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 2768 1161) (Block.part data11_10 0 2658))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2768 1161 (by decide +kernel)) (Block.ok.part holds11_10 0 2658 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 2859 1070) (Block.part data11_9 0 2768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2859 1070 (by decide +kernel)) (Block.ok.part holds11_9 0 2768 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3056 873) (Block.part data11_8 0 2859))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3056 873 (by decide +kernel)) (Block.ok.part holds11_8 0 2859 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3194 735) (Block.part data11_7 0 3056))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3194 735 (by decide +kernel)) (Block.ok.part holds11_7 0 3056 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3227 703) (Block.part data11_6 0 3194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3227 703 (by decide +kernel)) (Block.ok.part holds11_6 0 3194 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3190 739) (Block.part data11_5 0 3227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3190 739 (by decide +kernel)) (Block.ok.part holds11_5 0 3227 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3282 647) (Block.part data11_4 0 3190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3282 647 (by decide +kernel)) (Block.ok.part holds11_4 0 3190 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3389 540) (Block.part data11_3 0 3282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3389 540 (by decide +kernel)) (Block.ok.part holds11_3 0 3282 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3533 396) (Block.part data11_2 0 3389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3533 396 (by decide +kernel)) (Block.ok.part holds11_2 0 3389 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3695 234) (Block.part data11_1 0 3533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3695 234 (by decide +kernel)) (Block.ok.part holds11_1 0 3533 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3695)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3695 (by decide +kernel))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_15 3523 371) data10_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3523 371 (by decide +kernel)) holds10_16)

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_14 3276 618) (Block.part data10_15 0 3523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3276 618 (by decide +kernel)) (Block.ok.part holds10_15 0 3523 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_13 3152 742) (Block.part data10_14 0 3276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3152 742 (by decide +kernel)) (Block.ok.part holds10_14 0 3276 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_12 3058 836) (Block.part data10_13 0 3152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 3058 836 (by decide +kernel)) (Block.ok.part holds10_13 0 3152 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_11 3024 870) (Block.part data10_12 0 3058))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3024 870 (by decide +kernel)) (Block.ok.part holds10_12 0 3058 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_10 2945 949) (Block.part data10_11 0 3024))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2945 949 (by decide +kernel)) (Block.ok.part holds10_11 0 3024 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_9 2789 1105) (Block.part data10_10 0 2945))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2789 1105 (by decide +kernel)) (Block.ok.part holds10_10 0 2945 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 2710 1185) (Block.part data10_9 0 2789))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2710 1185 (by decide +kernel)) (Block.ok.part holds10_9 0 2789 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 2528 1366) (Block.part data10_8 0 2710))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2528 1366 (by decide +kernel)) (Block.ok.part holds10_8 0 2710 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 2142 1752) (Block.part data10_7 0 2528))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2142 1752 (by decide +kernel)) (Block.ok.part holds10_7 0 2528 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 1699 2195) (Block.part data10_6 0 2142))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1699 2195 (by decide +kernel)) (Block.ok.part holds10_6 0 2142 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 1298 2596) (Block.part data10_5 0 1699))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1298 2596 (by decide +kernel)) (Block.ok.part holds10_5 0 1699 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 908 2986) (Block.part data10_4 0 1298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 908 2986 (by decide +kernel)) (Block.ok.part holds10_4 0 1298 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 496 3398) (Block.part data10_3 0 908))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 496 3398 (by decide +kernel)) (Block.ok.part holds10_3 0 908 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 135 3759) (Block.part data10_2 0 496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 135 3759 (by decide +kernel)) (Block.ok.part holds10_2 0 496 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 135 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 2887 983) data9_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2887 983 (by decide +kernel)) holds9_15)

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 1942 1928) (Block.part data9_14 0 2887))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1942 1928 (by decide +kernel)) (Block.ok.part holds9_14 0 2887 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 1149 2720) (Block.part data9_13 0 1942))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1149 2720 (by decide +kernel)) (Block.ok.part holds9_13 0 1942 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_11 375 3495) (Block.part data9_12 0 1149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 375 3495 (by decide +kernel)) (Block.ok.part holds9_12 0 1149 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 3419 450) (Block.add data9_10 (Block.part data9_11 0 375)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3419 450 (by decide +kernel)) (Block.ok.add holds9_10 (Block.ok.part holds9_11 0 375 (by decide +kernel))))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 2570 1300) (Block.part data9_9 0 3419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2570 1300 (by decide +kernel)) (Block.ok.part holds9_9 0 3419 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 1742 2128) (Block.part data9_8 0 2570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1742 2128 (by decide +kernel)) (Block.ok.part holds9_8 0 2570 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 749 3120) (Block.part data9_7 0 1742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 749 3120 (by decide +kernel)) (Block.ok.part holds9_7 0 1742 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 3604 266) (Block.add data9_5 (Block.part data9_6 0 749)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3604 266 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 749 (by decide +kernel))))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2597 1272) (Block.part data9_4 0 3604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2597 1272 (by decide +kernel)) (Block.ok.part holds9_4 0 3604 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1645 2225) (Block.part data9_3 0 2597))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1645 2225 (by decide +kernel)) (Block.ok.part holds9_3 0 2597 (by decide +kernel)))
