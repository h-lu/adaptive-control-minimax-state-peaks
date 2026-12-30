module

public import PeakReview.Proofs.Edge16S105.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,542 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_25 3783 222) (Block.add data20_26 (Block.part data20_27 0 6)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3783 222 (by decide +kernel)) (Block.ok.add holds20_26 (Block.ok.part holds20_27 0 6 (by decide +kernel))))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_24 3545 461) (Block.part data20_25 0 3783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3545 461 (by decide +kernel)) (Block.ok.part holds20_25 0 3783 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_23 3336 670) (Block.part data20_24 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3336 670 (by decide +kernel)) (Block.ok.part holds20_24 0 3545 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_22 3027 978) (Block.part data20_23 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3027 978 (by decide +kernel)) (Block.ok.part holds20_23 0 3336 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_21 2684 1322) (Block.part data20_22 0 3027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2684 1322 (by decide +kernel)) (Block.ok.part holds20_22 0 3027 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_20 2270 1735) (Block.part data20_21 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2270 1735 (by decide +kernel)) (Block.ok.part holds20_21 0 2684 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_19 1734 2272) (Block.part data20_20 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1734 2272 (by decide +kernel)) (Block.ok.part holds20_20 0 2270 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_18 1063 2943) (Block.part data20_19 0 1734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1063 2943 (by decide +kernel)) (Block.ok.part holds20_19 0 1734 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_17 602 3403) (Block.part data20_18 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 602 3403 (by decide +kernel)) (Block.ok.part holds20_18 0 1063 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_16 64 3942) (Block.part data20_17 0 602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 64 3942 (by decide +kernel)) (Block.ok.part holds20_17 0 602 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 3532 474) (Block.add data20_15 (Block.part data20_16 0 64)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3532 474 (by decide +kernel)) (Block.ok.add holds20_15 (Block.ok.part holds20_16 0 64 (by decide +kernel))))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 2929 1077) (Block.part data20_14 0 3532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2929 1077 (by decide +kernel)) (Block.ok.part holds20_14 0 3532 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_12 2151 1854) (Block.part data20_13 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2151 1854 (by decide +kernel)) (Block.ok.part holds20_13 0 2929 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_11 1690 2316) (Block.part data20_12 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1690 2316 (by decide +kernel)) (Block.ok.part holds20_12 0 2151 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_10 1332 2673) (Block.part data20_11 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1332 2673 (by decide +kernel)) (Block.ok.part holds20_11 0 1690 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_9 1053 2953) (Block.part data20_10 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1053 2953 (by decide +kernel)) (Block.ok.part holds20_10 0 1332 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_8 567 3439) (Block.part data20_9 0 1053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 567 3439 (by decide +kernel)) (Block.ok.part holds20_9 0 1053 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_7 91 3914) (Block.part data20_8 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 91 3914 (by decide +kernel)) (Block.ok.part holds20_8 0 567 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 3609 396) (Block.add data20_6 (Block.part data20_7 0 91)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3609 396 (by decide +kernel)) (Block.ok.add holds20_6 (Block.ok.part holds20_7 0 91 (by decide +kernel))))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 2950 1056) (Block.part data20_5 0 3609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2950 1056 (by decide +kernel)) (Block.ok.part holds20_5 0 3609 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 2293 1713) (Block.part data20_4 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2293 1713 (by decide +kernel)) (Block.ok.part holds20_4 0 2950 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 1620 2385) (Block.part data20_3 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1620 2385 (by decide +kernel)) (Block.ok.part holds20_3 0 2293 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 859 3147) (Block.part data20_2 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 859 3147 (by decide +kernel)) (Block.ok.part holds20_2 0 1620 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 859 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.part data19_49 31 3929)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_49 31 3929 (by decide +kernel))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_48 45 3915) (Block.part data19_49 0 31))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 45 3915 (by decide +kernel)) (Block.ok.part holds19_49 0 31 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_46 3859 101) (Block.add data19_47 (Block.part data19_48 0 45)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 3859 101 (by decide +kernel)) (Block.ok.add holds19_47 (Block.ok.part holds19_48 0 45 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_45 3654 305) (Block.part data19_46 0 3859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3654 305 (by decide +kernel)) (Block.ok.part holds19_46 0 3859 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_44 3390 570) (Block.part data19_45 0 3654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3390 570 (by decide +kernel)) (Block.ok.part holds19_45 0 3654 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_43 3131 828) (Block.part data19_44 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3131 828 (by decide +kernel)) (Block.ok.part holds19_44 0 3390 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_42 2689 1271) (Block.part data19_43 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2689 1271 (by decide +kernel)) (Block.ok.part holds19_43 0 3131 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_41 2106 1853) (Block.part data19_42 0 2689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2106 1853 (by decide +kernel)) (Block.ok.part holds19_42 0 2689 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_40 1420 2540) (Block.part data19_41 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1420 2540 (by decide +kernel)) (Block.ok.part holds19_41 0 2106 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_39 794 3165) (Block.part data19_40 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 794 3165 (by decide +kernel)) (Block.ok.part holds19_40 0 1420 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_38 66 3894) (Block.part data19_39 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 66 3894 (by decide +kernel)) (Block.ok.part holds19_39 0 794 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_36 3234 726) (Block.add data19_37 (Block.part data19_38 0 66)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 3234 726 (by decide +kernel)) (Block.ok.add holds19_37 (Block.ok.part holds19_38 0 66 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_35 2500 1459) (Block.part data19_36 0 3234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2500 1459 (by decide +kernel)) (Block.ok.part holds19_36 0 3234 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_34 1679 2281) (Block.part data19_35 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1679 2281 (by decide +kernel)) (Block.ok.part holds19_35 0 2500 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_33 936 3023) (Block.part data19_34 0 1679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 936 3023 (by decide +kernel)) (Block.ok.part holds19_34 0 1679 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_32 147 3813) (Block.part data19_33 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 147 3813 (by decide +kernel)) (Block.ok.part holds19_33 0 936 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_30 3219 741) (Block.add data19_31 (Block.part data19_32 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3219 741 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 147 (by decide +kernel))))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_29 2336 1623) (Block.part data19_30 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2336 1623 (by decide +kernel)) (Block.ok.part holds19_30 0 3219 (by decide +kernel)))
