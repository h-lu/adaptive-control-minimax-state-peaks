module

public import PeakReview.Proofs.Press22.Part00044

/-! Terminal root 22. The kernel checks every transition on 146,960 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_41 : Block.ok 22 data33_41 :=
  Block.pass (b := (Block.add (Block.part data34_42 1374 2685) (Block.part data34_43 0 696))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_42 1374 2685 (by decide +kernel)) (Block.ok.part holds34_43 0 696 (by decide +kernel)))

theorem holds33_40 : Block.ok 22 data33_40 :=
  Block.pass (b := (Block.add (Block.part data34_41 2002 2058) (Block.part data34_42 0 1374))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_41 2002 2058 (by decide +kernel)) (Block.ok.part holds34_42 0 1374 (by decide +kernel)))

theorem holds33_39 : Block.ok 22 data33_39 :=
  Block.pass (b := (Block.add (Block.part data34_40 2552 1507) (Block.part data34_41 0 2002))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_40 2552 1507 (by decide +kernel)) (Block.ok.part holds34_41 0 2002 (by decide +kernel)))

theorem holds33_38 : Block.ok 22 data33_38 :=
  Block.pass (b := (Block.add (Block.part data34_39 3145 915) (Block.part data34_40 0 2552))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_39 3145 915 (by decide +kernel)) (Block.ok.part holds34_40 0 2552 (by decide +kernel)))

theorem holds33_37 : Block.ok 22 data33_37 :=
  Block.pass (b := (Block.add (Block.part data34_38 3653 406) (Block.part data34_39 0 3145))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_38 3653 406 (by decide +kernel)) (Block.ok.part holds34_39 0 3145 (by decide +kernel)))

theorem holds33_36 : Block.ok 22 data33_36 :=
  Block.pass (b := (Block.add (Block.part data34_37 3772 288) (Block.part data34_38 0 3653))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_37 3772 288 (by decide +kernel)) (Block.ok.part holds34_38 0 3653 (by decide +kernel)))

theorem holds33_35 : Block.ok 22 data33_35 :=
  Block.pass (b := (Block.add (Block.part data34_36 3494 565) (Block.part data34_37 0 3772))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_36 3494 565 (by decide +kernel)) (Block.ok.part holds34_37 0 3772 (by decide +kernel)))

theorem holds33_34 : Block.ok 22 data33_34 :=
  Block.pass (b := (Block.add (Block.part data34_35 3281 779) (Block.part data34_36 0 3494))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_35 3281 779 (by decide +kernel)) (Block.ok.part holds34_36 0 3494 (by decide +kernel)))

theorem holds33_33 : Block.ok 22 data33_33 :=
  Block.pass (b := (Block.add (Block.part data34_34 2863 1197) (Block.part data34_35 0 3281))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_34 2863 1197 (by decide +kernel)) (Block.ok.part holds34_35 0 3281 (by decide +kernel)))

theorem holds33_32 : Block.ok 22 data33_32 :=
  Block.pass (b := (Block.add (Block.part data34_33 2681 1378) (Block.part data34_34 0 2863))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_33 2681 1378 (by decide +kernel)) (Block.ok.part holds34_34 0 2863 (by decide +kernel)))

theorem holds33_31 : Block.ok 22 data33_31 :=
  Block.pass (b := (Block.add (Block.part data34_32 2552 1508) (Block.part data34_33 0 2681))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_32 2552 1508 (by decide +kernel)) (Block.ok.part holds34_33 0 2681 (by decide +kernel)))

theorem holds33_30 : Block.ok 22 data33_30 :=
  Block.pass (b := (Block.add (Block.part data34_31 2398 1661) (Block.part data34_32 0 2552))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_31 2398 1661 (by decide +kernel)) (Block.ok.part holds34_32 0 2552 (by decide +kernel)))

theorem holds33_29 : Block.ok 22 data33_29 :=
  Block.pass (b := (Block.add (Block.part data34_30 2154 1906) (Block.part data34_31 0 2398))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_30 2154 1906 (by decide +kernel)) (Block.ok.part holds34_31 0 2398 (by decide +kernel)))

theorem holds33_28 : Block.ok 22 data33_28 :=
  Block.pass (b := (Block.add (Block.part data34_29 1839 2220) (Block.part data34_30 0 2154))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_29 1839 2220 (by decide +kernel)) (Block.ok.part holds34_30 0 2154 (by decide +kernel)))

theorem holds33_27 : Block.ok 22 data33_27 :=
  Block.pass (b := (Block.add (Block.part data34_28 1502 2558) (Block.part data34_29 0 1839))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_28 1502 2558 (by decide +kernel)) (Block.ok.part holds34_29 0 1839 (by decide +kernel)))

theorem holds33_26 : Block.ok 22 data33_26 :=
  Block.pass (b := (Block.add (Block.part data34_27 1175 2884) (Block.part data34_28 0 1502))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_27 1175 2884 (by decide +kernel)) (Block.ok.part holds34_28 0 1502 (by decide +kernel)))

theorem holds33_25 : Block.ok 22 data33_25 :=
  Block.pass (b := (Block.add (Block.part data34_26 796 3264) (Block.part data34_27 0 1175))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_26 796 3264 (by decide +kernel)) (Block.ok.part holds34_27 0 1175 (by decide +kernel)))

theorem holds33_24 : Block.ok 22 data33_24 :=
  Block.pass (b := (Block.add (Block.part data34_25 533 3527) (Block.part data34_26 0 796))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_25 533 3527 (by decide +kernel)) (Block.ok.part holds34_26 0 796 (by decide +kernel)))

theorem holds33_23 : Block.ok 22 data33_23 :=
  Block.pass (b := (Block.add (Block.part data34_24 487 3572) (Block.part data34_25 0 533))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_24 487 3572 (by decide +kernel)) (Block.ok.part holds34_25 0 533 (by decide +kernel)))

theorem holds33_22 : Block.ok 22 data33_22 :=
  Block.pass (b := (Block.add (Block.part data34_23 360 3700) (Block.part data34_24 0 487))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_23 360 3700 (by decide +kernel)) (Block.ok.part holds34_24 0 487 (by decide +kernel)))

theorem holds33_21 : Block.ok 22 data33_21 :=
  Block.pass (b := (Block.add (Block.part data34_22 167 3892) (Block.part data34_23 0 360))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_22 167 3892 (by decide +kernel)) (Block.ok.part holds34_23 0 360 (by decide +kernel)))

theorem holds33_20 : Block.ok 22 data33_20 :=
  Block.pass (b := (Block.add (Block.part data34_21 166 3894) (Block.part data34_22 0 167))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_21 166 3894 (by decide +kernel)) (Block.ok.part holds34_22 0 167 (by decide +kernel)))

theorem holds33_19 : Block.ok 22 data33_19 :=
  Block.pass (b := (Block.add (Block.part data34_20 111 3948) (Block.part data34_21 0 166))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_20 111 3948 (by decide +kernel)) (Block.ok.part holds34_21 0 166 (by decide +kernel)))

theorem holds33_18 : Block.ok 22 data33_18 :=
  Block.pass (b := (Block.add (Block.part data34_18 3963 96) (Block.add data34_19 (Block.part data34_20 0 111)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_18 3963 96 (by decide +kernel)) (Block.ok.add holds34_19 (Block.ok.part holds34_20 0 111 (by decide +kernel))))

theorem holds33_17 : Block.ok 22 data33_17 :=
  Block.pass (b := (Block.add (Block.part data34_17 3767 293) (Block.part data34_18 0 3963))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_17 3767 293 (by decide +kernel)) (Block.ok.part holds34_18 0 3963 (by decide +kernel)))

theorem holds33_16 : Block.ok 22 data33_16 :=
  Block.pass (b := (Block.add (Block.part data34_16 3690 370) (Block.part data34_17 0 3767))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_16 3690 370 (by decide +kernel)) (Block.ok.part holds34_17 0 3767 (by decide +kernel)))

theorem holds33_15 : Block.ok 22 data33_15 :=
  Block.pass (b := (Block.add (Block.part data34_15 3549 510) (Block.part data34_16 0 3690))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_15 3549 510 (by decide +kernel)) (Block.ok.part holds34_16 0 3690 (by decide +kernel)))

theorem holds33_14 : Block.ok 22 data33_14 :=
  Block.pass (b := (Block.add (Block.part data34_14 3184 876) (Block.part data34_15 0 3549))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_14 3184 876 (by decide +kernel)) (Block.ok.part holds34_15 0 3549 (by decide +kernel)))

theorem holds33_13 : Block.ok 22 data33_13 :=
  Block.pass (b := (Block.add (Block.part data34_13 2846 1213) (Block.part data34_14 0 3184))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_13 2846 1213 (by decide +kernel)) (Block.ok.part holds34_14 0 3184 (by decide +kernel)))

theorem holds33_12 : Block.ok 22 data33_12 :=
  Block.pass (b := (Block.add (Block.part data34_12 2442 1618) (Block.part data34_13 0 2846))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_12 2442 1618 (by decide +kernel)) (Block.ok.part holds34_13 0 2846 (by decide +kernel)))

theorem holds33_11 : Block.ok 22 data33_11 :=
  Block.pass (b := (Block.add (Block.part data34_11 1977 2082) (Block.part data34_12 0 2442))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_11 1977 2082 (by decide +kernel)) (Block.ok.part holds34_12 0 2442 (by decide +kernel)))

theorem holds33_10 : Block.ok 22 data33_10 :=
  Block.pass (b := (Block.add (Block.part data34_10 1631 2429) (Block.part data34_11 0 1977))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_10 1631 2429 (by decide +kernel)) (Block.ok.part holds34_11 0 1977 (by decide +kernel)))

theorem holds33_9 : Block.ok 22 data33_9 :=
  Block.pass (b := (Block.add (Block.part data34_9 1277 2782) (Block.part data34_10 0 1631))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_9 1277 2782 (by decide +kernel)) (Block.ok.part holds34_10 0 1631 (by decide +kernel)))

theorem holds33_8 : Block.ok 22 data33_8 :=
  Block.pass (b := (Block.add (Block.part data34_8 993 3067) (Block.part data34_9 0 1277))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_8 993 3067 (by decide +kernel)) (Block.ok.part holds34_9 0 1277 (by decide +kernel)))

theorem holds33_7 : Block.ok 22 data33_7 :=
  Block.pass (b := (Block.add (Block.part data34_7 751 3309) (Block.part data34_8 0 993))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_7 751 3309 (by decide +kernel)) (Block.ok.part holds34_8 0 993 (by decide +kernel)))

theorem holds33_6 : Block.ok 22 data33_6 :=
  Block.pass (b := (Block.add (Block.part data34_6 442 3617) (Block.part data34_7 0 751))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_6 442 3617 (by decide +kernel)) (Block.ok.part holds34_7 0 751 (by decide +kernel)))
