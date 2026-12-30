module

public import PeakReview.Proofs.Edge16S090.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,834 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_33 963 3013) (Block.part data20_34 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 963 3013 (by decide +kernel)) (Block.ok.part holds20_34 0 1480 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_32 417 3559) (Block.part data20_33 0 963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 417 3559 (by decide +kernel)) (Block.ok.part holds20_33 0 963 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_30 3813 163) (Block.add data20_31 (Block.part data20_32 0 417)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3813 163 (by decide +kernel)) (Block.ok.add holds20_31 (Block.ok.part holds20_32 0 417 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_29 3209 766) (Block.part data20_30 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3209 766 (by decide +kernel)) (Block.ok.part holds20_30 0 3813 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_28 2670 1306) (Block.part data20_29 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2670 1306 (by decide +kernel)) (Block.ok.part holds20_29 0 3209 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_27 1992 1984) (Block.part data20_28 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1992 1984 (by decide +kernel)) (Block.ok.part holds20_28 0 2670 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_26 1364 2612) (Block.part data20_27 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1364 2612 (by decide +kernel)) (Block.ok.part holds20_27 0 1992 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_25 713 3263) (Block.part data20_26 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 713 3263 (by decide +kernel)) (Block.ok.part holds20_26 0 1364 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_23 3894 82) (Block.add data20_24 (Block.part data20_25 0 713)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3894 82 (by decide +kernel)) (Block.ok.add holds20_24 (Block.ok.part holds20_25 0 713 (by decide +kernel))))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_22 3128 848) (Block.part data20_23 0 3894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3128 848 (by decide +kernel)) (Block.ok.part holds20_23 0 3894 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_21 2361 1615) (Block.part data20_22 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2361 1615 (by decide +kernel)) (Block.ok.part holds20_22 0 3128 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_20 1754 2222) (Block.part data20_21 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1754 2222 (by decide +kernel)) (Block.ok.part holds20_21 0 2361 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_19 1004 2971) (Block.part data20_20 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1004 2971 (by decide +kernel)) (Block.ok.part holds20_20 0 1754 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_18 218 3758) (Block.part data20_19 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 218 3758 (by decide +kernel)) (Block.ok.part holds20_19 0 1004 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_16 3450 526) (Block.add data20_17 (Block.part data20_18 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3450 526 (by decide +kernel)) (Block.ok.add holds20_17 (Block.ok.part holds20_18 0 218 (by decide +kernel))))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_15 2737 1239) (Block.part data20_16 0 3450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2737 1239 (by decide +kernel)) (Block.ok.part holds20_16 0 3450 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_14 2094 1882) (Block.part data20_15 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2094 1882 (by decide +kernel)) (Block.ok.part holds20_15 0 2737 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_13 1330 2646) (Block.part data20_14 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1330 2646 (by decide +kernel)) (Block.ok.part holds20_14 0 2094 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_12 626 3350) (Block.part data20_13 0 1330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 626 3350 (by decide +kernel)) (Block.ok.part holds20_13 0 1330 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_10 3838 138) (Block.add data20_11 (Block.part data20_12 0 626)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3838 138 (by decide +kernel)) (Block.ok.add holds20_11 (Block.ok.part holds20_12 0 626 (by decide +kernel))))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_9 3028 947) (Block.part data20_10 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3028 947 (by decide +kernel)) (Block.ok.part holds20_10 0 3838 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_8 2082 1894) (Block.part data20_9 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2082 1894 (by decide +kernel)) (Block.ok.part holds20_9 0 3028 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_7 1222 2754) (Block.part data20_8 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1222 2754 (by decide +kernel)) (Block.ok.part holds20_8 0 2082 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_6 408 3568) (Block.part data20_7 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 408 3568 (by decide +kernel)) (Block.ok.part holds20_7 0 1222 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 3623 353) (Block.add data20_5 (Block.part data20_6 0 408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3623 353 (by decide +kernel)) (Block.ok.add holds20_5 (Block.ok.part holds20_6 0 408 (by decide +kernel))))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 2757 1219) (Block.part data20_4 0 3623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2757 1219 (by decide +kernel)) (Block.ok.part holds20_4 0 3623 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 1803 2173) (Block.part data20_3 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1803 2173 (by decide +kernel)) (Block.ok.part holds20_3 0 2757 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 884 3092) (Block.part data20_2 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 884 3092 (by decide +kernel)) (Block.ok.part holds20_2 0 1803 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 884 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_49 2995 1024) data19_50)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2995 1024 (by decide +kernel)) holds19_50)

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_48 1963 2056) (Block.part data19_49 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 1963 2056 (by decide +kernel)) (Block.ok.part holds19_49 0 2995 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_47 833 3186) (Block.part data19_48 0 1963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 833 3186 (by decide +kernel)) (Block.ok.part holds19_48 0 1963 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_45 3782 237) (Block.add data19_46 (Block.part data19_47 0 833)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3782 237 (by decide +kernel)) (Block.ok.add holds19_46 (Block.ok.part holds19_47 0 833 (by decide +kernel))))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_44 2617 1402) (Block.part data19_45 0 3782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 2617 1402 (by decide +kernel)) (Block.ok.part holds19_45 0 3782 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_43 1617 2402) (Block.part data19_44 0 2617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 1617 2402 (by decide +kernel)) (Block.ok.part holds19_44 0 2617 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_42 560 3459) (Block.part data19_43 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 560 3459 (by decide +kernel)) (Block.ok.part holds19_43 0 1617 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_40 3507 512) (Block.add data19_41 (Block.part data19_42 0 560)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3507 512 (by decide +kernel)) (Block.ok.add holds19_41 (Block.ok.part holds19_42 0 560 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_39 2356 1663) (Block.part data19_40 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2356 1663 (by decide +kernel)) (Block.ok.part holds19_40 0 3507 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_38 1319 2700) (Block.part data19_39 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1319 2700 (by decide +kernel)) (Block.ok.part holds19_39 0 2356 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_37 311 3709) (Block.part data19_38 0 1319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 311 3709 (by decide +kernel)) (Block.ok.part holds19_38 0 1319 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_35 3358 661) (Block.add data19_36 (Block.part data19_37 0 311)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3358 661 (by decide +kernel)) (Block.ok.add holds19_36 (Block.ok.part holds19_37 0 311 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_34 2284 1735) (Block.part data19_35 0 3358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2284 1735 (by decide +kernel)) (Block.ok.part holds19_35 0 3358 (by decide +kernel)))
