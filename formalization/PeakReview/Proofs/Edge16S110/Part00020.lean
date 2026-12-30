module

public import PeakReview.Proofs.Edge16S110.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,880 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_4 1407 2531) (Block.part Edge16S110S006.data0_5 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_4 1407 2531 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_5 0 2458 (by decide +kernel)))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_3 390 3548) (Block.part Edge16S110S006.data0_4 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_3 390 3548 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_4 0 1407 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_1 3192 746) (Block.add Edge16S110S006.data0_2 (Block.part Edge16S110S006.data0_3 0 390)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_1 3192 746 (by decide +kernel)) (Block.ok.add Edge16S110S006.holds0_2 (Block.ok.part Edge16S110S006.holds0_3 0 390 (by decide +kernel))))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S006.data0_0 2041 1896) (Block.part Edge16S110S006.data0_1 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S006.holds0_0 2041 1896 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_1 0 3192 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_12 1011 2927) (Block.part Edge16S110S006.data0_0 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_12 1011 2927 (by decide +kernel)) (Block.ok.part Edge16S110S006.holds0_0 0 2041 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_10 3871 67) (Block.add Edge16S110S005.data0_11 (Block.part Edge16S110S005.data0_12 0 1011)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_10 3871 67 (by decide +kernel)) (Block.ok.add Edge16S110S005.holds0_11 (Block.ok.part Edge16S110S005.holds0_12 0 1011 (by decide +kernel))))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_9 2729 1209) (Block.part Edge16S110S005.data0_10 0 3871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_9 2729 1209 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_10 0 3871 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_8 1750 2188) (Block.part Edge16S110S005.data0_9 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_8 1750 2188 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_9 0 2729 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_7 630 3308) (Block.part Edge16S110S005.data0_8 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_7 630 3308 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_8 0 1750 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_5 3526 412) (Block.add Edge16S110S005.data0_6 (Block.part Edge16S110S005.data0_7 0 630)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_5 3526 412 (by decide +kernel)) (Block.ok.add Edge16S110S005.holds0_6 (Block.ok.part Edge16S110S005.holds0_7 0 630 (by decide +kernel))))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_4 2448 1490) (Block.part Edge16S110S005.data0_5 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_4 2448 1490 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_5 0 3526 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_3 1494 2444) (Block.part Edge16S110S005.data0_4 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_3 1494 2444 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_4 0 2448 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_2 544 3394) (Block.part Edge16S110S005.data0_3 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_2 544 3394 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_3 0 1494 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S005.data0_0 3511 426) (Block.add Edge16S110S005.data0_1 (Block.part Edge16S110S005.data0_2 0 544)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S005.holds0_0 3511 426 (by decide +kernel)) (Block.ok.add Edge16S110S005.holds0_1 (Block.ok.part Edge16S110S005.holds0_2 0 544 (by decide +kernel))))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_12 2477 1461) (Block.part Edge16S110S005.data0_0 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_12 2477 1461 (by decide +kernel)) (Block.ok.part Edge16S110S005.holds0_0 0 3511 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_11 1379 2559) (Block.part Edge16S110S004.data0_12 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_11 1379 2559 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_12 0 2477 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_10 442 3496) (Block.part Edge16S110S004.data0_11 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_10 442 3496 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_11 0 1379 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_8 3364 574) (Block.add Edge16S110S004.data0_9 (Block.part Edge16S110S004.data0_10 0 442)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_8 3364 574 (by decide +kernel)) (Block.ok.add Edge16S110S004.holds0_9 (Block.ok.part Edge16S110S004.holds0_10 0 442 (by decide +kernel))))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_7 2412 1526) (Block.part Edge16S110S004.data0_8 0 3364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_7 2412 1526 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_8 0 3364 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_6 1697 2241) (Block.part Edge16S110S004.data0_7 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_6 1697 2241 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_7 0 2412 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_5 871 3067) (Block.part Edge16S110S004.data0_6 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_5 871 3067 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_6 0 1697 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_4 64 3874) (Block.part Edge16S110S004.data0_5 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_4 64 3874 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_5 0 871 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_2 3133 805) (Block.add Edge16S110S004.data0_3 (Block.part Edge16S110S004.data0_4 0 64)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_2 3133 805 (by decide +kernel)) (Block.ok.add Edge16S110S004.holds0_3 (Block.ok.part Edge16S110S004.holds0_4 0 64 (by decide +kernel))))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_1 2158 1780) (Block.part Edge16S110S004.data0_2 0 3133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_1 2158 1780 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_2 0 3133 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S004.data0_0 1277 2660) (Block.part Edge16S110S004.data0_1 0 2158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S004.holds0_0 1277 2660 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_1 0 2158 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_12 331 3607) (Block.part Edge16S110S004.data0_0 0 1277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_12 331 3607 (by decide +kernel)) (Block.ok.part Edge16S110S004.holds0_0 0 1277 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_10 3454 484) (Block.add Edge16S110S003.data0_11 (Block.part Edge16S110S003.data0_12 0 331)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_10 3454 484 (by decide +kernel)) (Block.ok.add Edge16S110S003.holds0_11 (Block.ok.part Edge16S110S003.holds0_12 0 331 (by decide +kernel))))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_9 2747 1191) (Block.part Edge16S110S003.data0_10 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_9 2747 1191 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_10 0 3454 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_8 2060 1878) (Block.part Edge16S110S003.data0_9 0 2747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_8 2060 1878 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_9 0 2747 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_7 1316 2622) (Block.part Edge16S110S003.data0_8 0 2060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_7 1316 2622 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_8 0 2060 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_6 715 3222) (Block.part Edge16S110S003.data0_7 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_6 715 3222 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_7 0 1316 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_5 12 3926) (Block.part Edge16S110S003.data0_6 0 715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_5 12 3926 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_6 0 715 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_3 3327 611) (Block.add Edge16S110S003.data0_4 (Block.part Edge16S110S003.data0_5 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_3 3327 611 (by decide +kernel)) (Block.ok.add Edge16S110S003.holds0_4 (Block.ok.part Edge16S110S003.holds0_5 0 12 (by decide +kernel))))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_2 2681 1257) (Block.part Edge16S110S003.data0_3 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_2 2681 1257 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_3 0 3327 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_1 1957 1981) (Block.part Edge16S110S003.data0_2 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_1 1957 1981 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_2 0 2681 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S003.data0_0 1381 2556) (Block.part Edge16S110S003.data0_1 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S003.holds0_0 1381 2556 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_1 0 1957 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_12 647 3291) (Block.part Edge16S110S003.data0_0 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_12 647 3291 (by decide +kernel)) (Block.ok.part Edge16S110S003.holds0_0 0 1381 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_11 24 3914) (Block.part Edge16S110S002.data0_12 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_11 24 3914 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_12 0 647 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_9 3471 467) (Block.add Edge16S110S002.data0_10 (Block.part Edge16S110S002.data0_11 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_9 3471 467 (by decide +kernel)) (Block.ok.add Edge16S110S002.holds0_10 (Block.ok.part Edge16S110S002.holds0_11 0 24 (by decide +kernel))))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_8 2937 1001) (Block.part Edge16S110S002.data0_9 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_8 2937 1001 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_9 0 3471 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_7 2335 1603) (Block.part Edge16S110S002.data0_8 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_7 2335 1603 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_8 0 2937 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S110S002.data0_6 1770 2167) (Block.part Edge16S110S002.data0_7 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S110S002.holds0_6 1770 2167 (by decide +kernel)) (Block.ok.part Edge16S110S002.holds0_7 0 2335 (by decide +kernel)))
