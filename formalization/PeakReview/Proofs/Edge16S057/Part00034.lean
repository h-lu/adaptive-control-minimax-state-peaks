module

public import PeakReview.Proofs.Edge16S057.Part00027

/-! Terminal root 16. The kernel checks every transition on 163,862 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S057
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 828 3124) (Block.part data17_2 0 1633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 828 3124 (by decide +kernel)) (Block.ok.part holds17_2 0 1633 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 828 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 2813 1124) data16_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2813 1124 (by decide +kernel)) holds16_20)

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 1745 2192) (Block.part data16_19 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1745 2192 (by decide +kernel)) (Block.ok.part holds16_19 0 2813 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 553 3384) (Block.part data16_18 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 553 3384 (by decide +kernel)) (Block.ok.part holds16_18 0 1745 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 3212 725) (Block.add data16_16 (Block.part data16_17 0 553)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3212 725 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 553 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 1953 1984) (Block.part data16_15 0 3212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1953 1984 (by decide +kernel)) (Block.ok.part holds16_15 0 3212 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 719 3218) (Block.part data16_14 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 719 3218 (by decide +kernel)) (Block.ok.part holds16_14 0 1953 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3247 690) (Block.add data16_12 (Block.part data16_13 0 719)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3247 690 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 719 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1883 2053) (Block.part data16_11 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1883 2053 (by decide +kernel)) (Block.ok.part holds16_11 0 3247 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 557 3380) (Block.part data16_10 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 557 3380 (by decide +kernel)) (Block.ok.part holds16_10 0 1883 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3157 780) (Block.add data16_8 (Block.part data16_9 0 557)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3157 780 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 557 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1893 2044) (Block.part data16_7 0 3157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1893 2044 (by decide +kernel)) (Block.ok.part holds16_7 0 3157 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 703 3234) (Block.part data16_6 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 703 3234 (by decide +kernel)) (Block.ok.part holds16_6 0 1893 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3469 468) (Block.add data16_4 (Block.part data16_5 0 703)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3469 468 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 703 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2312 1625) (Block.part data16_3 0 3469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2312 1625 (by decide +kernel)) (Block.ok.part holds16_3 0 3469 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1183 2754) (Block.part data16_2 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1183 2754 (by decide +kernel)) (Block.ok.part holds16_2 0 2312 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1183 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 3368 655) data15_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3368 655 (by decide +kernel)) holds15_15)

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 2652 1372) (Block.part data15_14 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2652 1372 (by decide +kernel)) (Block.ok.part holds15_14 0 3368 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 1755 2268) (Block.part data15_13 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1755 2268 (by decide +kernel)) (Block.ok.part holds15_13 0 2652 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 858 3165) (Block.part data15_12 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 858 3165 (by decide +kernel)) (Block.ok.part holds15_12 0 1755 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3997 26) (Block.add data15_10 (Block.part data15_11 0 858)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3997 26 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 858 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2978 1045) (Block.part data15_9 0 3997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2978 1045 (by decide +kernel)) (Block.ok.part holds15_9 0 3997 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1951 2073) (Block.part data15_8 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1951 2073 (by decide +kernel)) (Block.ok.part holds15_8 0 2978 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 838 3185) (Block.part data15_7 0 1951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 838 3185 (by decide +kernel)) (Block.ok.part holds15_7 0 1951 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3871 152) (Block.add data15_5 (Block.part data15_6 0 838)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3871 152 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 838 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2926 1097) (Block.part data15_4 0 3871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2926 1097 (by decide +kernel)) (Block.ok.part holds15_4 0 3871 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1984 2040) (Block.part data15_3 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1984 2040 (by decide +kernel)) (Block.ok.part holds15_3 0 2926 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1035 2988) (Block.part data15_2 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1035 2988 (by decide +kernel)) (Block.ok.part holds15_2 0 1984 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1035 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 3294 559) data14_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 3294 559 (by decide +kernel)) holds14_12)

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 2791 1062) (Block.part data14_11 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2791 1062 (by decide +kernel)) (Block.ok.part holds14_11 0 3294 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2154 1699) (Block.part data14_10 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2154 1699 (by decide +kernel)) (Block.ok.part holds14_10 0 2791 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1475 2379) (Block.part data14_9 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1475 2379 (by decide +kernel)) (Block.ok.part holds14_9 0 2154 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 770 3083) (Block.part data14_8 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 770 3083 (by decide +kernel)) (Block.ok.part holds14_8 0 1475 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 120 3733) (Block.part data14_7 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 120 3733 (by decide +kernel)) (Block.ok.part holds14_7 0 770 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3320 534) (Block.add data14_5 (Block.part data14_6 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3320 534 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 120 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2495 1358) (Block.part data14_4 0 3320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2495 1358 (by decide +kernel)) (Block.ok.part holds14_4 0 3320 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1723 2130) (Block.part data14_3 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1723 2130 (by decide +kernel)) (Block.ok.part holds14_3 0 2495 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 890 2963) (Block.part data14_2 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 890 2963 (by decide +kernel)) (Block.ok.part holds14_2 0 1723 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 890 (by decide +kernel)))
