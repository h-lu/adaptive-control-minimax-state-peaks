module

public import PeakReview.Proofs.Edge16S106.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,883 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_32 1085 2939) (Block.part data20_33 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1085 2939 (by decide +kernel)) (Block.ok.part holds20_33 0 1875 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_31 287 3737) (Block.part data20_32 0 1085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 287 3737 (by decide +kernel)) (Block.ok.part holds20_32 0 1085 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_29 3378 646) (Block.add data20_30 (Block.part data20_31 0 287)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3378 646 (by decide +kernel)) (Block.ok.add holds20_30 (Block.ok.part holds20_31 0 287 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_28 2529 1495) (Block.part data20_29 0 3378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2529 1495 (by decide +kernel)) (Block.ok.part holds20_29 0 3378 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_27 1718 2306) (Block.part data20_28 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1718 2306 (by decide +kernel)) (Block.ok.part holds20_28 0 2529 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_26 795 3229) (Block.part data20_27 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 795 3229 (by decide +kernel)) (Block.ok.part holds20_27 0 1718 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_25 66 3957) (Block.part data20_26 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 66 3957 (by decide +kernel)) (Block.ok.part holds20_26 0 795 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_23 3181 843) (Block.add data20_24 (Block.part data20_25 0 66)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3181 843 (by decide +kernel)) (Block.ok.add holds20_24 (Block.ok.part holds20_25 0 66 (by decide +kernel))))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_22 2374 1650) (Block.part data20_23 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2374 1650 (by decide +kernel)) (Block.ok.part holds20_23 0 3181 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_21 1618 2406) (Block.part data20_22 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1618 2406 (by decide +kernel)) (Block.ok.part holds20_22 0 2374 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_20 980 3044) (Block.part data20_21 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 980 3044 (by decide +kernel)) (Block.ok.part holds20_21 0 1618 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_19 303 3721) (Block.part data20_20 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 303 3721 (by decide +kernel)) (Block.ok.part holds20_20 0 980 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 3725 298) (Block.add data20_18 (Block.part data20_19 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3725 298 (by decide +kernel)) (Block.ok.add holds20_18 (Block.ok.part holds20_19 0 303 (by decide +kernel))))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 3074 950) (Block.part data20_17 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3074 950 (by decide +kernel)) (Block.ok.part holds20_17 0 3725 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 2390 1634) (Block.part data20_16 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2390 1634 (by decide +kernel)) (Block.ok.part holds20_16 0 3074 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 1782 2242) (Block.part data20_15 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1782 2242 (by decide +kernel)) (Block.ok.part holds20_15 0 2390 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 1153 2871) (Block.part data20_14 0 1782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1153 2871 (by decide +kernel)) (Block.ok.part holds20_14 0 1782 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_12 636 3388) (Block.part data20_13 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 636 3388 (by decide +kernel)) (Block.ok.part holds20_13 0 1153 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_11 169 3855) (Block.part data20_12 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 169 3855 (by decide +kernel)) (Block.ok.part holds20_12 0 636 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 3817 207) (Block.add data20_10 (Block.part data20_11 0 169)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3817 207 (by decide +kernel)) (Block.ok.add holds20_10 (Block.ok.part holds20_11 0 169 (by decide +kernel))))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 3406 617) (Block.part data20_9 0 3817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3406 617 (by decide +kernel)) (Block.ok.part holds20_9 0 3817 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 2922 1102) (Block.part data20_8 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2922 1102 (by decide +kernel)) (Block.ok.part holds20_8 0 3406 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 2452 1572) (Block.part data20_7 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2452 1572 (by decide +kernel)) (Block.ok.part holds20_7 0 2922 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1862 2162) (Block.part data20_6 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1862 2162 (by decide +kernel)) (Block.ok.part holds20_6 0 2452 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1442 2582) (Block.part data20_5 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1442 2582 (by decide +kernel)) (Block.ok.part holds20_5 0 1862 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1050 2974) (Block.part data20_4 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1050 2974 (by decide +kernel)) (Block.ok.part holds20_4 0 1442 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 627 3397) (Block.part data20_3 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 627 3397 (by decide +kernel)) (Block.ok.part holds20_3 0 1050 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 240 3784) (Block.part data20_2 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 240 3784 (by decide +kernel)) (Block.ok.part holds20_2 0 627 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 240 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_49 2778 1191) data19_50)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2778 1191 (by decide +kernel)) holds19_50)

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_48 1578 2391) (Block.part data19_49 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 1578 2391 (by decide +kernel)) (Block.ok.part holds19_49 0 2778 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_47 359 3610) (Block.part data19_48 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 359 3610 (by decide +kernel)) (Block.ok.part holds19_48 0 1578 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_45 3036 933) (Block.add data19_46 (Block.part data19_47 0 359)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3036 933 (by decide +kernel)) (Block.ok.add holds19_46 (Block.ok.part holds19_47 0 359 (by decide +kernel))))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_44 1825 2145) (Block.part data19_45 0 3036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 1825 2145 (by decide +kernel)) (Block.ok.part holds19_45 0 3036 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_43 567 3402) (Block.part data19_44 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 567 3402 (by decide +kernel)) (Block.ok.part holds19_44 0 1825 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_41 3084 885) (Block.add data19_42 (Block.part data19_43 0 567)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3084 885 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 567 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_40 1613 2356) (Block.part data19_41 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1613 2356 (by decide +kernel)) (Block.ok.part holds19_41 0 3084 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_39 255 3714) (Block.part data19_40 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 255 3714 (by decide +kernel)) (Block.ok.part holds19_40 0 1613 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_37 2916 1053) (Block.add data19_38 (Block.part data19_39 0 255)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2916 1053 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 255 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_36 1538 2431) (Block.part data19_37 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1538 2431 (by decide +kernel)) (Block.ok.part holds19_37 0 2916 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_35 23 3946) (Block.part data19_36 0 1538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 23 3946 (by decide +kernel)) (Block.ok.part holds19_36 0 1538 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_33 2714 1255) (Block.add data19_34 (Block.part data19_35 0 23)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2714 1255 (by decide +kernel)) (Block.ok.add holds19_34 (Block.ok.part holds19_35 0 23 (by decide +kernel))))
