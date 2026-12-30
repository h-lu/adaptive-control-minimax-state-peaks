module

public import PeakReview.Proofs.Edge16S018.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,547 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 1843 2186) (Block.part data23_11 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1843 2186 (by decide +kernel)) (Block.ok.part holds23_11 0 1659 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 2018 2011) (Block.part data23_10 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2018 2011 (by decide +kernel)) (Block.ok.part holds23_10 0 1843 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 2192 1837) (Block.part data23_9 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2192 1837 (by decide +kernel)) (Block.ok.part holds23_9 0 2018 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 2363 1666) (Block.part data23_8 0 2192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2363 1666 (by decide +kernel)) (Block.ok.part holds23_8 0 2192 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 2660 1369) (Block.part data23_7 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2660 1369 (by decide +kernel)) (Block.ok.part holds23_7 0 2363 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2944 1085) (Block.part data23_6 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2944 1085 (by decide +kernel)) (Block.ok.part holds23_6 0 2660 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 3082 947) (Block.part data23_5 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3082 947 (by decide +kernel)) (Block.ok.part holds23_5 0 2944 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3250 779) (Block.part data23_4 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3250 779 (by decide +kernel)) (Block.ok.part holds23_4 0 3082 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3415 614) (Block.part data23_3 0 3250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3415 614 (by decide +kernel)) (Block.ok.part holds23_3 0 3250 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3763 266) (Block.part data23_2 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3763 266 (by decide +kernel)) (Block.ok.part holds23_2 0 3415 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3893 136) (Block.part data23_1 0 3763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3893 136 (by decide +kernel)) (Block.ok.part holds23_1 0 3763 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3893)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3893 (by decide +kernel))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.part data22_47 909 3045)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_47 909 3045 (by decide +kernel))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_46 1756 2198) (Block.part data22_47 0 909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 1756 2198 (by decide +kernel)) (Block.ok.part holds22_47 0 909 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_45 2358 1595) (Block.part data22_46 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 2358 1595 (by decide +kernel)) (Block.ok.part holds22_46 0 1756 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_44 2854 1100) (Block.part data22_45 0 2358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 2854 1100 (by decide +kernel)) (Block.ok.part holds22_45 0 2358 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_43 3347 606) (Block.part data22_44 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 3347 606 (by decide +kernel)) (Block.ok.part holds22_44 0 2854 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.part data22_43 91 3256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_43 91 3256 (by decide +kernel))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_42 715 3239) (Block.part data22_43 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 715 3239 (by decide +kernel)) (Block.ok.part holds22_43 0 91 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_41 1180 2773) (Block.part data22_42 0 715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 1180 2773 (by decide +kernel)) (Block.ok.part holds22_42 0 715 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_40 1607 2347) (Block.part data22_41 0 1180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 1607 2347 (by decide +kernel)) (Block.ok.part holds22_41 0 1180 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_39 2213 1741) (Block.part data22_40 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2213 1741 (by decide +kernel)) (Block.ok.part holds22_40 0 1607 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_38 2897 1056) (Block.part data22_39 0 2213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2897 1056 (by decide +kernel)) (Block.ok.part holds22_39 0 2213 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_37 3549 405) (Block.part data22_38 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3549 405 (by decide +kernel)) (Block.ok.part holds22_38 0 2897 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.part data22_37 303 3246)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_37 303 3246 (by decide +kernel))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 844 3109) (Block.part data22_37 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 844 3109 (by decide +kernel)) (Block.ok.part holds22_37 0 303 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 1351 2603) (Block.part data22_36 0 844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 1351 2603 (by decide +kernel)) (Block.ok.part holds22_36 0 844 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 1817 2136) (Block.part data22_35 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 1817 2136 (by decide +kernel)) (Block.ok.part holds22_35 0 1351 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 2456 1498) (Block.part data22_34 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 2456 1498 (by decide +kernel)) (Block.ok.part holds22_34 0 1817 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 3028 925) (Block.part data22_33 0 2456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3028 925 (by decide +kernel)) (Block.ok.part holds22_33 0 2456 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 3603 351) (Block.part data22_32 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3603 351 (by decide +kernel)) (Block.ok.part holds22_32 0 3028 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_31 176 3427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 176 3427 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_30 654 3300) (Block.part data22_31 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 654 3300 (by decide +kernel)) (Block.ok.part holds22_31 0 176 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_29 1171 2782) (Block.part data22_30 0 654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 1171 2782 (by decide +kernel)) (Block.ok.part holds22_30 0 654 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_28 1738 2216) (Block.part data22_29 0 1171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 1738 2216 (by decide +kernel)) (Block.ok.part holds22_29 0 1171 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_27 2213 1740) (Block.part data22_28 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2213 1740 (by decide +kernel)) (Block.ok.part holds22_28 0 1738 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_26 2612 1342) (Block.part data22_27 0 2213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 2612 1342 (by decide +kernel)) (Block.ok.part holds22_27 0 2213 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_25 3015 938) (Block.part data22_26 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3015 938 (by decide +kernel)) (Block.ok.part holds22_26 0 2612 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_24 3466 488) (Block.part data22_25 0 3015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3466 488 (by decide +kernel)) (Block.ok.part holds22_25 0 3015 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 3890 64) (Block.part data22_24 0 3466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3890 64 (by decide +kernel)) (Block.ok.part holds22_24 0 3466 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.part data22_23 382 3508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_23 382 3508 (by decide +kernel))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_22 813 3140) (Block.part data22_23 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 813 3140 (by decide +kernel)) (Block.ok.part holds22_23 0 382 (by decide +kernel)))
