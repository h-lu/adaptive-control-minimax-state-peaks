module

public import PeakReview.Proofs.Edge20S016.Part00076

/-! Terminal root 20. The kernel checks every transition on 164,793 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_10 3145 808) (Block.part data11_11 0 3230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3145 808 (by decide +kernel)) (Block.ok.part holds11_11 0 3230 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_9 2964 989) (Block.part data11_10 0 3145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2964 989 (by decide +kernel)) (Block.ok.part holds11_10 0 3145 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 2726 1226) (Block.part data11_9 0 2964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2726 1226 (by decide +kernel)) (Block.ok.part holds11_9 0 2964 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 2470 1483) (Block.part data11_8 0 2726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2470 1483 (by decide +kernel)) (Block.ok.part holds11_8 0 2726 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 2303 1650) (Block.part data11_7 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2303 1650 (by decide +kernel)) (Block.ok.part holds11_7 0 2470 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 2353 1599) (Block.part data11_6 0 2303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2353 1599 (by decide +kernel)) (Block.ok.part holds11_6 0 2303 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 1988 1965) (Block.part data11_5 0 2353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1988 1965 (by decide +kernel)) (Block.ok.part holds11_5 0 2353 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 1527 2426) (Block.part data11_4 0 1988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1527 2426 (by decide +kernel)) (Block.ok.part holds11_4 0 1988 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1034 2918) (Block.part data11_3 0 1527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1034 2918 (by decide +kernel)) (Block.ok.part holds11_3 0 1527 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 600 3353) (Block.part data11_2 0 1034))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 600 3353 (by decide +kernel)) (Block.ok.part holds11_2 0 1034 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 600 (by decide +kernel)))

theorem holds9_18 : Block.ok 20 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_20 3321 610) data10_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_20 3321 610 (by decide +kernel)) holds10_21)

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_19 2694 1237) (Block.part data10_20 0 3321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_19 2694 1237 (by decide +kernel)) (Block.ok.part holds10_20 0 3321 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_18 2108 1824) (Block.part data10_19 0 2694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 2108 1824 (by decide +kernel)) (Block.ok.part holds10_19 0 2694 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_17 1473 2458) (Block.part data10_18 0 2108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 1473 2458 (by decide +kernel)) (Block.ok.part holds10_18 0 2108 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_16 914 3017) (Block.part data10_17 0 1473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 914 3017 (by decide +kernel)) (Block.ok.part holds10_17 0 1473 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_15 319 3612) (Block.part data10_16 0 914))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 319 3612 (by decide +kernel)) (Block.ok.part holds10_16 0 914 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_13 3716 215) (Block.add data10_14 (Block.part data10_15 0 319)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3716 215 (by decide +kernel)) (Block.ok.add holds10_14 (Block.ok.part holds10_15 0 319 (by decide +kernel))))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_12 3260 671) (Block.part data10_13 0 3716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 3260 671 (by decide +kernel)) (Block.ok.part holds10_13 0 3716 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_11 2630 1301) (Block.part data10_12 0 3260))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2630 1301 (by decide +kernel)) (Block.ok.part holds10_12 0 3260 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_10 2137 1795) (Block.part data10_11 0 2630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2137 1795 (by decide +kernel)) (Block.ok.part holds10_11 0 2630 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_9 1553 2378) (Block.part data10_10 0 2137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1553 2378 (by decide +kernel)) (Block.ok.part holds10_10 0 2137 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_8 977 2954) (Block.part data10_9 0 1553))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 977 2954 (by decide +kernel)) (Block.ok.part holds10_9 0 1553 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_7 355 3577) (Block.part data10_8 0 977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 355 3577 (by decide +kernel)) (Block.ok.part holds10_8 0 977 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 3674 257) (Block.add data10_6 (Block.part data10_7 0 355)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3674 257 (by decide +kernel)) (Block.ok.add holds10_6 (Block.ok.part holds10_7 0 355 (by decide +kernel))))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 2879 1052) (Block.part data10_5 0 3674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2879 1052 (by decide +kernel)) (Block.ok.part holds10_5 0 3674 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 2224 1708) (Block.part data10_4 0 2879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2224 1708 (by decide +kernel)) (Block.ok.part holds10_4 0 2879 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 1539 2392) (Block.part data10_3 0 2224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1539 2392 (by decide +kernel)) (Block.ok.part holds10_3 0 2224 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 792 3139) (Block.part data10_2 0 1539))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 792 3139 (by decide +kernel)) (Block.ok.part holds10_2 0 1539 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 792))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 792 (by decide +kernel)))

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_17 3015 947) data9_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3015 947 (by decide +kernel)) holds9_18)

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_16 1954 2008) (Block.part data9_17 0 3015))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1954 2008 (by decide +kernel)) (Block.ok.part holds9_17 0 3015 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_15 1067 2895) (Block.part data9_16 0 1954))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1067 2895 (by decide +kernel)) (Block.ok.part holds9_16 0 1954 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_14 134 3828) (Block.part data9_15 0 1067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 134 3828 (by decide +kernel)) (Block.ok.part holds9_15 0 1067 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 3188 774) (Block.add data9_13 (Block.part data9_14 0 134)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3188 774 (by decide +kernel)) (Block.ok.add holds9_13 (Block.ok.part holds9_14 0 134 (by decide +kernel))))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_11 2273 1689) (Block.part data9_12 0 3188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2273 1689 (by decide +kernel)) (Block.ok.part holds9_12 0 3188 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_10 1335 2627) (Block.part data9_11 0 2273))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1335 2627 (by decide +kernel)) (Block.ok.part holds9_11 0 2273 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_9 479 3483) (Block.part data9_10 0 1335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 479 3483 (by decide +kernel)) (Block.ok.part holds9_10 0 1335 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 3418 544) (Block.add data9_8 (Block.part data9_9 0 479)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3418 544 (by decide +kernel)) (Block.ok.add holds9_8 (Block.ok.part holds9_9 0 479 (by decide +kernel))))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 2209 1753) (Block.part data9_7 0 3418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2209 1753 (by decide +kernel)) (Block.ok.part holds9_7 0 3418 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_5 1041 2921) (Block.part data9_6 0 2209))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1041 2921 (by decide +kernel)) (Block.ok.part holds9_6 0 2209 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 3889 73) (Block.add data9_4 (Block.part data9_5 0 1041)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3889 73 (by decide +kernel)) (Block.ok.add holds9_4 (Block.ok.part holds9_5 0 1041 (by decide +kernel))))
