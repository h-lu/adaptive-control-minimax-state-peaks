module

public import PeakReview.Proofs.Edge16S095.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,630 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_16 2119 1894) (Block.part data22_17 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2119 1894 (by decide +kernel)) (Block.ok.part holds22_17 0 698 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_15 3294 719) (Block.part data22_16 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3294 719 (by decide +kernel)) (Block.ok.part holds22_16 0 2119 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_15 773 2521)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 773 2521 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_14 2241 1772) (Block.part data22_15 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2241 1772 (by decide +kernel)) (Block.ok.part holds22_15 0 773 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_13 3406 607) (Block.part data22_14 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3406 607 (by decide +kernel)) (Block.ok.part holds22_14 0 2241 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_13 173 3233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 173 3233 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_12 940 3073) (Block.part data22_13 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 940 3073 (by decide +kernel)) (Block.ok.part holds22_13 0 173 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_11 2141 1872) (Block.part data22_12 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2141 1872 (by decide +kernel)) (Block.ok.part holds22_12 0 940 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_10 3234 779) (Block.part data22_11 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3234 779 (by decide +kernel)) (Block.ok.part holds22_11 0 2141 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_10 102 3132)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 102 3132 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 1643 2370) (Block.part data22_10 0 102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1643 2370 (by decide +kernel)) (Block.ok.part holds22_10 0 102 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 2933 1080) (Block.part data22_9 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2933 1080 (by decide +kernel)) (Block.ok.part holds22_9 0 1643 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 3886 127) (Block.part data22_8 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3886 127 (by decide +kernel)) (Block.ok.part holds22_8 0 2933 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_7 978 2908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 978 2908 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 2349 1664) (Block.part data22_7 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2349 1664 (by decide +kernel)) (Block.ok.part holds22_7 0 978 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 3274 739) (Block.part data22_6 0 2349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3274 739 (by decide +kernel)) (Block.ok.part holds22_6 0 2349 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_5 299 2975)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 299 2975 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 1484 2529) (Block.part data22_5 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1484 2529 (by decide +kernel)) (Block.ok.part holds22_5 0 299 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2663 1350) (Block.part data22_4 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2663 1350 (by decide +kernel)) (Block.ok.part holds22_4 0 1484 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3886 127) (Block.part data22_3 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3886 127 (by decide +kernel)) (Block.ok.part holds22_3 0 2663 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 718 3168)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 718 3168 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1432 2581) (Block.part data22_2 0 718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1432 2581 (by decide +kernel)) (Block.ok.part holds22_2 0 718 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2498 1515) (Block.part data22_1 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2498 1515 (by decide +kernel)) (Block.ok.part holds22_1 0 1432 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2498)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2498 (by decide +kernel))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_56 3295 670) data21_57)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 3295 670 (by decide +kernel)) holds21_57)

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_55 2704 1262) (Block.part data21_56 0 3295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 2704 1262 (by decide +kernel)) (Block.ok.part holds21_56 0 3295 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_54 2205 1760) (Block.part data21_55 0 2704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 2205 1760 (by decide +kernel)) (Block.ok.part holds21_55 0 2704 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_53 1701 2265) (Block.part data21_54 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1701 2265 (by decide +kernel)) (Block.ok.part holds21_54 0 2205 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_52 1269 2696) (Block.part data21_53 0 1701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1269 2696 (by decide +kernel)) (Block.ok.part holds21_53 0 1701 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_51 694 3272) (Block.part data21_52 0 1269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 694 3272 (by decide +kernel)) (Block.ok.part holds21_52 0 1269 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_50 8 3957) (Block.part data21_51 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 8 3957 (by decide +kernel)) (Block.ok.part holds21_51 0 694 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_48 3363 602) (Block.add data21_49 (Block.part data21_50 0 8)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3363 602 (by decide +kernel)) (Block.ok.add holds21_49 (Block.ok.part holds21_50 0 8 (by decide +kernel))))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_47 2863 1103) (Block.part data21_48 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 2863 1103 (by decide +kernel)) (Block.ok.part holds21_48 0 3363 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_46 2332 1633) (Block.part data21_47 0 2863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 2332 1633 (by decide +kernel)) (Block.ok.part holds21_47 0 2863 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_45 1985 1981) (Block.part data21_46 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1985 1981 (by decide +kernel)) (Block.ok.part holds21_46 0 2332 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_44 1717 2248) (Block.part data21_45 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1717 2248 (by decide +kernel)) (Block.ok.part holds21_45 0 1985 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_43 1482 2484) (Block.part data21_44 0 1717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1482 2484 (by decide +kernel)) (Block.ok.part holds21_44 0 1717 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_42 1238 2727) (Block.part data21_43 0 1482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1238 2727 (by decide +kernel)) (Block.ok.part holds21_43 0 1482 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_41 857 3109) (Block.part data21_42 0 1238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 857 3109 (by decide +kernel)) (Block.ok.part holds21_42 0 1238 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_40 519 3446) (Block.part data21_41 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 519 3446 (by decide +kernel)) (Block.ok.part holds21_41 0 857 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_39 80 3886) (Block.part data21_40 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 80 3886 (by decide +kernel)) (Block.ok.part holds21_40 0 519 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_37 3652 314) (Block.add data21_38 (Block.part data21_39 0 80)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3652 314 (by decide +kernel)) (Block.ok.add holds21_38 (Block.ok.part holds21_39 0 80 (by decide +kernel))))
