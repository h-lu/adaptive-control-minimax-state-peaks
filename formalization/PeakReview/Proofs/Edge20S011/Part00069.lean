module

public import PeakReview.Proofs.Edge20S011.Part00062

/-! Terminal root 20. The kernel checks every transition on 162,159 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3788 200) (Block.part data11_3 0 3751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3788 200 (by decide +kernel)) (Block.ok.part holds11_3 0 3751 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3889 100) (Block.part data11_2 0 3788))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3889 100 (by decide +kernel)) (Block.ok.part holds11_2 0 3788 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3925 63) (Block.part data11_1 0 3889))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3925 63 (by decide +kernel)) (Block.ok.part holds11_1 0 3889 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3925)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3925 (by decide +kernel))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_15 3459 470) data10_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3459 470 (by decide +kernel)) holds10_16)

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_14 3172 756) (Block.part data10_15 0 3459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3172 756 (by decide +kernel)) (Block.ok.part holds10_15 0 3459 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_13 2897 1032) (Block.part data10_14 0 3172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2897 1032 (by decide +kernel)) (Block.ok.part holds10_14 0 3172 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_12 2617 1312) (Block.part data10_13 0 2897))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 2617 1312 (by decide +kernel)) (Block.ok.part holds10_13 0 2897 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_11 2284 1644) (Block.part data10_12 0 2617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2284 1644 (by decide +kernel)) (Block.ok.part holds10_12 0 2617 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_10 2077 1852) (Block.part data10_11 0 2284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2077 1852 (by decide +kernel)) (Block.ok.part holds10_11 0 2284 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_9 1886 2043) (Block.part data10_10 0 2077))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1886 2043 (by decide +kernel)) (Block.ok.part holds10_10 0 2077 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 1619 2309) (Block.part data10_9 0 1886))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1619 2309 (by decide +kernel)) (Block.ok.part holds10_9 0 1886 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 1560 2369) (Block.part data10_8 0 1619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1560 2369 (by decide +kernel)) (Block.ok.part holds10_8 0 1619 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 1320 2609) (Block.part data10_7 0 1560))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1320 2609 (by decide +kernel)) (Block.ok.part holds10_7 0 1560 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 1074 2854) (Block.part data10_6 0 1320))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1074 2854 (by decide +kernel)) (Block.ok.part holds10_6 0 1320 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 743 3186) (Block.part data10_5 0 1074))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 743 3186 (by decide +kernel)) (Block.ok.part holds10_5 0 1074 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 399 3530) (Block.part data10_4 0 743))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 399 3530 (by decide +kernel)) (Block.ok.part holds10_4 0 743 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 59 3869) (Block.part data10_3 0 399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 59 3869 (by decide +kernel)) (Block.ok.part holds10_3 0 399 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3876 52) (Block.add data10_1 (Block.part data10_2 0 59)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3876 52 (by decide +kernel)) (Block.ok.add holds10_1 (Block.ok.part holds10_2 0 59 (by decide +kernel))))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3876)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3876 (by decide +kernel))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_14 3461 508) data9_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3461 508 (by decide +kernel)) holds9_15)

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_13 2901 1068) (Block.part data9_14 0 3461))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2901 1068 (by decide +kernel)) (Block.ok.part holds9_14 0 3461 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_12 2262 1707) (Block.part data9_13 0 2901))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2262 1707 (by decide +kernel)) (Block.ok.part holds9_13 0 2901 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 1567 2402) (Block.part data9_12 0 2262))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1567 2402 (by decide +kernel)) (Block.ok.part holds9_12 0 2262 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 1073 2896) (Block.part data9_11 0 1567))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1073 2896 (by decide +kernel)) (Block.ok.part holds9_11 0 1567 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 484 3485) (Block.part data9_10 0 1073))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 484 3485 (by decide +kernel)) (Block.ok.part holds9_10 0 1073 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 12 3957) (Block.part data9_9 0 484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 12 3957 (by decide +kernel)) (Block.ok.part holds9_9 0 484 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_6 3478 491) (Block.add data9_7 (Block.part data9_8 0 12)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3478 491 (by decide +kernel)) (Block.ok.add holds9_7 (Block.ok.part holds9_8 0 12 (by decide +kernel))))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 2954 1015) (Block.part data9_6 0 3478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2954 1015 (by decide +kernel)) (Block.ok.part holds9_6 0 3478 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2314 1655) (Block.part data9_5 0 2954))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2314 1655 (by decide +kernel)) (Block.ok.part holds9_5 0 2954 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 1718 2251) (Block.part data9_4 0 2314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1718 2251 (by decide +kernel)) (Block.ok.part holds9_4 0 2314 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1047 2922) (Block.part data9_3 0 1718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1047 2922 (by decide +kernel)) (Block.ok.part holds9_3 0 1718 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 508 3461) (Block.part data9_2 0 1047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 508 3461 (by decide +kernel)) (Block.ok.part holds9_2 0 1047 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 508))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 508 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_12 2326 1424) data8_13)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 2326 1424 (by decide +kernel)) holds8_13)

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_11 805 2945) (Block.part data8_12 0 2326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 805 2945 (by decide +kernel)) (Block.ok.part holds8_12 0 2326 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 2949 801) (Block.add data8_10 (Block.part data8_11 0 805)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2949 801 (by decide +kernel)) (Block.ok.add holds8_10 (Block.ok.part holds8_11 0 805 (by decide +kernel))))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_8 1482 2268) (Block.part data8_9 0 2949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1482 2268 (by decide +kernel)) (Block.ok.part holds8_9 0 2949 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 3684 66) (Block.add data8_7 (Block.part data8_8 0 1482)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3684 66 (by decide +kernel)) (Block.ok.add holds8_7 (Block.ok.part holds8_8 0 1482 (by decide +kernel))))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 2260 1490) (Block.part data8_6 0 3684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2260 1490 (by decide +kernel)) (Block.ok.part holds8_6 0 3684 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 767 2983) (Block.part data8_5 0 2260))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 767 2983 (by decide +kernel)) (Block.ok.part holds8_5 0 2260 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 3008 742) (Block.add data8_3 (Block.part data8_4 0 767)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3008 742 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 767 (by decide +kernel))))
