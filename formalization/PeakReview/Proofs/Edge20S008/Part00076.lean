module

public import PeakReview.Proofs.Edge20S008.Part00069

/-! Terminal root 20. The kernel checks every transition on 164,231 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 3752 46) (Block.add data10_9 (Block.part data10_10 0 635)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3752 46 (by decide +kernel)) (Block.ok.add holds10_9 (Block.ok.part holds10_10 0 635 (by decide +kernel))))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 3207 590) (Block.part data10_8 0 3752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3207 590 (by decide +kernel)) (Block.ok.part holds10_8 0 3752 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 2770 1028) (Block.part data10_7 0 3207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2770 1028 (by decide +kernel)) (Block.ok.part holds10_7 0 3207 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 2336 1462) (Block.part data10_6 0 2770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2336 1462 (by decide +kernel)) (Block.ok.part holds10_6 0 2770 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 1804 1993) (Block.part data10_5 0 2336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1804 1993 (by decide +kernel)) (Block.ok.part holds10_5 0 2336 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 1204 2594) (Block.part data10_4 0 1804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1204 2594 (by decide +kernel)) (Block.ok.part holds10_4 0 1804 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 768 3029) (Block.part data10_3 0 1204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 768 3029 (by decide +kernel)) (Block.ok.part holds10_3 0 1204 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 334 3464) (Block.part data10_2 0 768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 334 3464 (by decide +kernel)) (Block.ok.part holds10_2 0 768 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 334 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_13 3277 671) data9_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3277 671 (by decide +kernel)) holds9_14)

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_12 2552 1396) (Block.part data9_13 0 3277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2552 1396 (by decide +kernel)) (Block.ok.part holds9_13 0 3277 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 1910 2038) (Block.part data9_12 0 2552))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1910 2038 (by decide +kernel)) (Block.ok.part holds9_12 0 2552 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 1425 2523) (Block.part data9_11 0 1910))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1425 2523 (by decide +kernel)) (Block.ok.part holds9_11 0 1910 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 844 3105) (Block.part data9_10 0 1425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 844 3105 (by decide +kernel)) (Block.ok.part holds9_10 0 1425 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 91 3857) (Block.part data9_9 0 844))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 91 3857 (by decide +kernel)) (Block.ok.part holds9_9 0 844 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_6 3363 585) (Block.add data9_7 (Block.part data9_8 0 91)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3363 585 (by decide +kernel)) (Block.ok.add holds9_7 (Block.ok.part holds9_8 0 91 (by decide +kernel))))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 2725 1223) (Block.part data9_6 0 3363))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2725 1223 (by decide +kernel)) (Block.ok.part holds9_6 0 3363 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2055 1894) (Block.part data9_5 0 2725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2055 1894 (by decide +kernel)) (Block.ok.part holds9_5 0 2725 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 1486 2462) (Block.part data9_4 0 2055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1486 2462 (by decide +kernel)) (Block.ok.part holds9_4 0 2055 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 961 2987) (Block.part data9_3 0 1486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 961 2987 (by decide +kernel)) (Block.ok.part holds9_3 0 1486 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 456 3492) (Block.part data9_2 0 961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 456 3492 (by decide +kernel)) (Block.ok.part holds9_2 0 961 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 456))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 456 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_11 1829 1909) data8_12)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1829 1909 (by decide +kernel)) holds8_12)

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_10 49 3688) (Block.part data8_11 0 1829))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 49 3688 (by decide +kernel)) (Block.ok.part holds8_11 0 1829 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_8 2063 1675) (Block.add data8_9 (Block.part data8_10 0 49)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2063 1675 (by decide +kernel)) (Block.ok.add holds8_9 (Block.ok.part holds8_10 0 49 (by decide +kernel))))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_7 394 3343) (Block.part data8_8 0 2063))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 394 3343 (by decide +kernel)) (Block.ok.part holds8_8 0 2063 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 2381 1356) (Block.add data8_6 (Block.part data8_7 0 394)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2381 1356 (by decide +kernel)) (Block.ok.add holds8_6 (Block.ok.part holds8_7 0 394 (by decide +kernel))))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 824 2914) (Block.part data8_5 0 2381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 824 2914 (by decide +kernel)) (Block.ok.part holds8_5 0 2381 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2939 798) (Block.add data8_3 (Block.part data8_4 0 824)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2939 798 (by decide +kernel)) (Block.ok.add holds8_3 (Block.ok.part holds8_4 0 824 (by decide +kernel))))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1487 2251) (Block.part data8_2 0 2939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1487 2251 (by decide +kernel)) (Block.ok.part holds8_2 0 2939 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1487 (by decide +kernel)))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 2009 1965) data7_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2009 1965 (by decide +kernel)) holds7_8)

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_6 74 3899) (Block.part data7_7 0 2009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 74 3899 (by decide +kernel)) (Block.ok.part holds7_7 0 2009 (by decide +kernel)))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 2031 1942) (Block.add data7_5 (Block.part data7_6 0 74)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2031 1942 (by decide +kernel)) (Block.ok.add holds7_5 (Block.ok.part holds7_6 0 74 (by decide +kernel))))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_3 24 3950) (Block.part data7_4 0 2031))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 24 3950 (by decide +kernel)) (Block.ok.part holds7_4 0 2031 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 2036 1938) (Block.add data7_2 (Block.part data7_3 0 24)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2036 1938 (by decide +kernel)) (Block.ok.add holds7_2 (Block.ok.part holds7_3 0 24 (by decide +kernel))))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 2036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 2036 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3295 720) data6_5)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3295 720 (by decide +kernel)) holds6_5)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2516 1499) (Block.part data6_4 0 3295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2516 1499 (by decide +kernel)) (Block.ok.part holds6_4 0 3295 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1703 2312) (Block.part data6_3 0 2516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1703 2312 (by decide +kernel)) (Block.ok.part holds6_3 0 2516 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 867 3148) (Block.part data6_2 0 1703))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 867 3148 (by decide +kernel)) (Block.ok.part holds6_2 0 1703 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 867 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_3 1231 2015) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1231 2015 (by decide +kernel)) holds5_4)
