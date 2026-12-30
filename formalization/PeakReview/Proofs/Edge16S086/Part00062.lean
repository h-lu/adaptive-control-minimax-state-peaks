module

public import PeakReview.Proofs.Edge16S086.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,633 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_41 2897 1100) (Block.add data18_42 (Block.part data18_43 0 233)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 2897 1100 (by decide +kernel)) (Block.ok.add holds18_42 (Block.ok.part holds18_43 0 233 (by decide +kernel))))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_40 1774 2224) (Block.part data18_41 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1774 2224 (by decide +kernel)) (Block.ok.part holds18_41 0 2897 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_39 549 3448) (Block.part data18_40 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 549 3448 (by decide +kernel)) (Block.ok.part holds18_40 0 1774 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 3270 727) (Block.add data18_38 (Block.part data18_39 0 549)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3270 727 (by decide +kernel)) (Block.ok.add holds18_38 (Block.ok.part holds18_39 0 549 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 2004 1994) (Block.part data18_37 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2004 1994 (by decide +kernel)) (Block.ok.part holds18_37 0 3270 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_35 772 3225) (Block.part data18_36 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 772 3225 (by decide +kernel)) (Block.ok.part holds18_36 0 2004 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 3541 456) (Block.add data18_34 (Block.part data18_35 0 772)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3541 456 (by decide +kernel)) (Block.ok.add holds18_34 (Block.ok.part holds18_35 0 772 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_32 2235 1763) (Block.part data18_33 0 3541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2235 1763 (by decide +kernel)) (Block.ok.part holds18_33 0 3541 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_31 908 3089) (Block.part data18_32 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 908 3089 (by decide +kernel)) (Block.ok.part holds18_32 0 2235 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 3626 371) (Block.add data18_30 (Block.part data18_31 0 908)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3626 371 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 908 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 2459 1539) (Block.part data18_29 0 3626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 2459 1539 (by decide +kernel)) (Block.ok.part holds18_29 0 3626 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_27 1127 2870) (Block.part data18_28 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 1127 2870 (by decide +kernel)) (Block.ok.part holds18_28 0 2459 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 3982 15) (Block.add data18_26 (Block.part data18_27 0 1127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3982 15 (by decide +kernel)) (Block.ok.add holds18_26 (Block.ok.part holds18_27 0 1127 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 2773 1225) (Block.part data18_25 0 3982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2773 1225 (by decide +kernel)) (Block.ok.part holds18_25 0 3982 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 1460 2537) (Block.part data18_24 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1460 2537 (by decide +kernel)) (Block.ok.part holds18_24 0 2773 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 204 3794) (Block.part data18_23 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 204 3794 (by decide +kernel)) (Block.ok.part holds18_23 0 1460 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 2811 1187) (Block.add data18_21 (Block.part data18_22 0 204)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2811 1187 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 204 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 1472 2525) (Block.part data18_20 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1472 2525 (by decide +kernel)) (Block.ok.part holds18_20 0 2811 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 239 3759) (Block.part data18_19 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 239 3759 (by decide +kernel)) (Block.ok.part holds18_19 0 1472 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 3165 833) (Block.add data18_17 (Block.part data18_18 0 239)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3165 833 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 239 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 1931 2066) (Block.part data18_16 0 3165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1931 2066 (by decide +kernel)) (Block.ok.part holds18_16 0 3165 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 615 3383) (Block.part data18_15 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 615 3383 (by decide +kernel)) (Block.ok.part holds18_15 0 1931 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 3357 641) (Block.add data18_13 (Block.part data18_14 0 615)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3357 641 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 615 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 2232 1765) (Block.part data18_12 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2232 1765 (by decide +kernel)) (Block.ok.part holds18_12 0 3357 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 1088 2910) (Block.part data18_11 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1088 2910 (by decide +kernel)) (Block.ok.part holds18_11 0 2232 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3954 44) (Block.add data18_9 (Block.part data18_10 0 1088)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3954 44 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 1088 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2695 1302) (Block.part data18_8 0 3954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2695 1302 (by decide +kernel)) (Block.ok.part holds18_8 0 3954 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1384 2614) (Block.part data18_7 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1384 2614 (by decide +kernel)) (Block.ok.part holds18_7 0 2695 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 306 3691) (Block.part data18_6 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 306 3691 (by decide +kernel)) (Block.ok.part holds18_6 0 1384 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3309 688) (Block.add data18_4 (Block.part data18_5 0 306)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3309 688 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 306 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2203 1795) (Block.part data18_3 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2203 1795 (by decide +kernel)) (Block.ok.part holds18_3 0 3309 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1059 2938) (Block.part data18_2 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1059 2938 (by decide +kernel)) (Block.ok.part holds18_2 0 2203 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1059 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_52 2701 1328) data17_53)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 2701 1328 (by decide +kernel)) holds17_53)

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_51 1159 2870) (Block.part data17_52 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 1159 2870 (by decide +kernel)) (Block.ok.part holds17_52 0 2701 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_49 3633 396) (Block.add data17_50 (Block.part data17_51 0 1159)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 3633 396 (by decide +kernel)) (Block.ok.add holds17_50 (Block.ok.part holds17_51 0 1159 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_48 2216 1813) (Block.part data17_49 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 2216 1813 (by decide +kernel)) (Block.ok.part holds17_49 0 3633 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_47 764 3266) (Block.part data17_48 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 764 3266 (by decide +kernel)) (Block.ok.part holds17_48 0 2216 (by decide +kernel)))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_45 3397 632) (Block.add data17_46 (Block.part data17_47 0 764)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 3397 632 (by decide +kernel)) (Block.ok.add holds17_46 (Block.ok.part holds17_47 0 764 (by decide +kernel))))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_44 1978 2051) (Block.part data17_45 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 1978 2051 (by decide +kernel)) (Block.ok.part holds17_45 0 3397 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_43 526 3503) (Block.part data17_44 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 526 3503 (by decide +kernel)) (Block.ok.part holds17_44 0 1978 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_41 3029 1000) (Block.add data17_42 (Block.part data17_43 0 526)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 3029 1000 (by decide +kernel)) (Block.ok.add holds17_42 (Block.ok.part holds17_43 0 526 (by decide +kernel))))
