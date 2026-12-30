module

public import PeakReview.Proofs.Edge16S020.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,256 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_37 2072 1910) (Block.part data19_38 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2072 1910 (by decide +kernel)) (Block.ok.part holds19_38 0 3261 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_36 915 3068) (Block.part data19_37 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 915 3068 (by decide +kernel)) (Block.ok.part holds19_37 0 2072 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_34 3698 285) (Block.add data19_35 (Block.part data19_36 0 915)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3698 285 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 915 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_33 2595 1388) (Block.part data19_34 0 3698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2595 1388 (by decide +kernel)) (Block.ok.part holds19_34 0 3698 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_32 1464 2518) (Block.part data19_33 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1464 2518 (by decide +kernel)) (Block.ok.part holds19_33 0 2595 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_31 374 3609) (Block.part data19_32 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 374 3609 (by decide +kernel)) (Block.ok.part holds19_32 0 1464 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_29 3210 772) (Block.add data19_30 (Block.part data19_31 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3210 772 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 374 (by decide +kernel))))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_28 2092 1891) (Block.part data19_29 0 3210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2092 1891 (by decide +kernel)) (Block.ok.part holds19_29 0 3210 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_27 1022 2961) (Block.part data19_28 0 2092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1022 2961 (by decide +kernel)) (Block.ok.part holds19_28 0 2092 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 3916 67) (Block.add data19_26 (Block.part data19_27 0 1022)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3916 67 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 1022 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_24 2728 1255) (Block.part data19_25 0 3916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2728 1255 (by decide +kernel)) (Block.ok.part holds19_25 0 3916 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 1560 2422) (Block.part data19_24 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1560 2422 (by decide +kernel)) (Block.ok.part holds19_24 0 2728 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_22 467 3516) (Block.part data19_23 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 467 3516 (by decide +kernel)) (Block.ok.part holds19_23 0 1560 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 3404 578) (Block.add data19_21 (Block.part data19_22 0 467)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3404 578 (by decide +kernel)) (Block.ok.add holds19_21 (Block.ok.part holds19_22 0 467 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 2345 1638) (Block.part data19_20 0 3404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2345 1638 (by decide +kernel)) (Block.ok.part holds19_20 0 3404 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 1339 2644) (Block.part data19_19 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1339 2644 (by decide +kernel)) (Block.ok.part holds19_19 0 2345 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 424 3558) (Block.part data19_18 0 1339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 424 3558 (by decide +kernel)) (Block.ok.part holds19_18 0 1339 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 3356 627) (Block.add data19_16 (Block.part data19_17 0 424)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3356 627 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 424 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 2287 1695) (Block.part data19_15 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2287 1695 (by decide +kernel)) (Block.ok.part holds19_15 0 3356 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 1302 2681) (Block.part data19_14 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1302 2681 (by decide +kernel)) (Block.ok.part holds19_14 0 2287 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 301 3682) (Block.part data19_13 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 301 3682 (by decide +kernel)) (Block.ok.part holds19_13 0 1302 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 3239 744) (Block.add data19_11 (Block.part data19_12 0 301)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3239 744 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 301 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 2344 1639) (Block.part data19_10 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2344 1639 (by decide +kernel)) (Block.ok.part holds19_10 0 3239 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 1519 2463) (Block.part data19_9 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1519 2463 (by decide +kernel)) (Block.ok.part holds19_9 0 2344 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 725 3258) (Block.part data19_8 0 1519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 725 3258 (by decide +kernel)) (Block.ok.part holds19_8 0 1519 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 3789 193) (Block.add data19_6 (Block.part data19_7 0 725)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3789 193 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 725 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2956 1027) (Block.part data19_5 0 3789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2956 1027 (by decide +kernel)) (Block.ok.part holds19_5 0 3789 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2125 1858) (Block.part data19_4 0 2956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2125 1858 (by decide +kernel)) (Block.ok.part holds19_4 0 2956 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1440 2542) (Block.part data19_3 0 2125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1440 2542 (by decide +kernel)) (Block.ok.part holds19_3 0 2125 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 642 3341) (Block.part data19_2 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 642 3341 (by decide +kernel)) (Block.ok.part holds19_2 0 1440 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 642 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_56 2855 1157) data18_57)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 2855 1157 (by decide +kernel)) holds18_57)

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_55 1662 2350) (Block.part data18_56 0 2855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 1662 2350 (by decide +kernel)) (Block.ok.part holds18_56 0 2855 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_54 412 3600) (Block.part data18_55 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 412 3600 (by decide +kernel)) (Block.ok.part holds18_55 0 1662 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_52 3094 918) (Block.add data18_53 (Block.part data18_54 0 412)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 3094 918 (by decide +kernel)) (Block.ok.add holds18_53 (Block.ok.part holds18_54 0 412 (by decide +kernel))))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_51 1783 2230) (Block.part data18_52 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 1783 2230 (by decide +kernel)) (Block.ok.part holds18_52 0 3094 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_50 564 3448) (Block.part data18_51 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 564 3448 (by decide +kernel)) (Block.ok.part holds18_51 0 1783 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_48 3248 764) (Block.add data18_49 (Block.part data18_50 0 564)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 3248 764 (by decide +kernel)) (Block.ok.add holds18_49 (Block.ok.part holds18_50 0 564 (by decide +kernel))))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_47 2003 2009) (Block.part data18_48 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 2003 2009 (by decide +kernel)) (Block.ok.part holds18_48 0 3248 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_46 561 3451) (Block.part data18_47 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 561 3451 (by decide +kernel)) (Block.ok.part holds18_47 0 2003 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_44 3162 850) (Block.add data18_45 (Block.part data18_46 0 561)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 3162 850 (by decide +kernel)) (Block.ok.add holds18_45 (Block.ok.part holds18_46 0 561 (by decide +kernel))))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_43 1698 2314) (Block.part data18_44 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 1698 2314 (by decide +kernel)) (Block.ok.part holds18_44 0 3162 (by decide +kernel)))
