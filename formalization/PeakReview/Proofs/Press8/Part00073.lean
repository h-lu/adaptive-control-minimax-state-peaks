module

public import PeakReview.Proofs.Press8.Part00067

/-! Terminal root 8. The kernel checks every transition on 146,489 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds40_39 : Block.ok 8 data40_39 :=
  Block.pass (b := (Block.add (Block.part data41_28 2491 1588) (Block.part data41_29 0 1330))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_28 2491 1588 (by decide +kernel)) (Block.ok.part holds41_29 0 1330 (by decide +kernel)))

theorem holds40_38 : Block.ok 8 data40_38 :=
  Block.pass (b := (Block.add (Block.part data41_27 3685 394) (Block.part data41_28 0 2491))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_27 3685 394 (by decide +kernel)) (Block.ok.part holds41_28 0 2491 (by decide +kernel)))

theorem holds40_37 : Block.ok 8 data40_37 :=
  Block.pass (b := (Block.part data41_27 606 3079)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_27 606 3079 (by decide +kernel))

theorem holds40_36 : Block.ok 8 data40_36 :=
  Block.pass (b := (Block.add (Block.part data41_26 1681 2398) (Block.part data41_27 0 606))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_26 1681 2398 (by decide +kernel)) (Block.ok.part holds41_27 0 606 (by decide +kernel)))

theorem holds40_35 : Block.ok 8 data40_35 :=
  Block.pass (b := (Block.add (Block.part data41_25 2779 1300) (Block.part data41_26 0 1681))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_25 2779 1300 (by decide +kernel)) (Block.ok.part holds41_26 0 1681 (by decide +kernel)))

theorem holds40_34 : Block.ok 8 data40_34 :=
  Block.pass (b := (Block.add (Block.part data41_24 3705 374) (Block.part data41_25 0 2779))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_24 3705 374 (by decide +kernel)) (Block.ok.part holds41_25 0 2779 (by decide +kernel)))

theorem holds40_33 : Block.ok 8 data40_33 :=
  Block.pass (b := (Block.part data41_24 722 2983)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_24 722 2983 (by decide +kernel))

theorem holds40_32 : Block.ok 8 data40_32 :=
  Block.pass (b := (Block.add (Block.part data41_23 1648 2431) (Block.part data41_24 0 722))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_23 1648 2431 (by decide +kernel)) (Block.ok.part holds41_24 0 722 (by decide +kernel)))

theorem holds40_31 : Block.ok 8 data40_31 :=
  Block.pass (b := (Block.add (Block.part data41_22 2656 1423) (Block.part data41_23 0 1648))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_22 2656 1423 (by decide +kernel)) (Block.ok.part holds41_23 0 1648 (by decide +kernel)))

theorem holds40_30 : Block.ok 8 data40_30 :=
  Block.pass (b := (Block.add (Block.part data41_21 3560 519) (Block.part data41_22 0 2656))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_21 3560 519 (by decide +kernel)) (Block.ok.part holds41_22 0 2656 (by decide +kernel)))

theorem holds40_29 : Block.ok 8 data40_29 :=
  Block.pass (b := (Block.part data41_21 360 3200)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_21 360 3200 (by decide +kernel))

theorem holds40_28 : Block.ok 8 data40_28 :=
  Block.pass (b := (Block.add (Block.part data41_20 1289 2790) (Block.part data41_21 0 360))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_20 1289 2790 (by decide +kernel)) (Block.ok.part holds41_21 0 360 (by decide +kernel)))

theorem holds40_27 : Block.ok 8 data40_27 :=
  Block.pass (b := (Block.add (Block.part data41_19 2156 1923) (Block.part data41_20 0 1289))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_19 2156 1923 (by decide +kernel)) (Block.ok.part holds41_20 0 1289 (by decide +kernel)))

theorem holds40_26 : Block.ok 8 data40_26 :=
  Block.pass (b := (Block.add (Block.part data41_18 3029 1050) (Block.part data41_19 0 2156))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_18 3029 1050 (by decide +kernel)) (Block.ok.part holds41_19 0 2156 (by decide +kernel)))

theorem holds40_25 : Block.ok 8 data40_25 :=
  Block.pass (b := (Block.add (Block.part data41_17 3919 160) (Block.part data41_18 0 3029))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_17 3919 160 (by decide +kernel)) (Block.ok.part holds41_18 0 3029 (by decide +kernel)))

theorem holds40_24 : Block.ok 8 data40_24 :=
  Block.pass (b := (Block.part data41_17 868 3051)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_17 868 3051 (by decide +kernel))

theorem holds40_23 : Block.ok 8 data40_23 :=
  Block.pass (b := (Block.add (Block.part data41_16 2037 2042) (Block.part data41_17 0 868))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_16 2037 2042 (by decide +kernel)) (Block.ok.part holds41_17 0 868 (by decide +kernel)))

theorem holds40_22 : Block.ok 8 data40_22 :=
  Block.pass (b := (Block.add (Block.part data41_15 3050 1029) (Block.part data41_16 0 2037))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_15 3050 1029 (by decide +kernel)) (Block.ok.part holds41_16 0 2037 (by decide +kernel)))

theorem holds40_21 : Block.ok 8 data40_21 :=
  Block.pass (b := (Block.part data41_15 246 2804)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_15 246 2804 (by decide +kernel))

theorem holds40_20 : Block.ok 8 data40_20 :=
  Block.pass (b := (Block.add (Block.part data41_14 1454 2625) (Block.part data41_15 0 246))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_14 1454 2625 (by decide +kernel)) (Block.ok.part holds41_15 0 246 (by decide +kernel)))

theorem holds40_19 : Block.ok 8 data40_19 :=
  Block.pass (b := (Block.add (Block.part data41_13 2690 1389) (Block.part data41_14 0 1454))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_13 2690 1389 (by decide +kernel)) (Block.ok.part holds41_14 0 1454 (by decide +kernel)))

theorem holds40_18 : Block.ok 8 data40_18 :=
  Block.pass (b := (Block.add (Block.part data41_12 3833 246) (Block.part data41_13 0 2690))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_12 3833 246 (by decide +kernel)) (Block.ok.part holds41_13 0 2690 (by decide +kernel)))

theorem holds40_17 : Block.ok 8 data40_17 :=
  Block.pass (b := (Block.part data41_12 942 2891)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_12 942 2891 (by decide +kernel))

theorem holds40_16 : Block.ok 8 data40_16 :=
  Block.pass (b := (Block.add (Block.part data41_11 2227 1852) (Block.part data41_12 0 942))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_11 2227 1852 (by decide +kernel)) (Block.ok.part holds41_12 0 942 (by decide +kernel)))

theorem holds40_15 : Block.ok 8 data40_15 :=
  Block.pass (b := (Block.add (Block.part data41_10 3425 654) (Block.part data41_11 0 2227))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_10 3425 654 (by decide +kernel)) (Block.ok.part holds41_11 0 2227 (by decide +kernel)))

theorem holds40_14 : Block.ok 8 data40_14 :=
  Block.pass (b := (Block.part data41_10 677 2748)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_10 677 2748 (by decide +kernel))

theorem holds40_13 : Block.ok 8 data40_13 :=
  Block.pass (b := (Block.add (Block.part data41_9 1861 2218) (Block.part data41_10 0 677))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_9 1861 2218 (by decide +kernel)) (Block.ok.part holds41_10 0 677 (by decide +kernel)))

theorem holds40_12 : Block.ok 8 data40_12 :=
  Block.pass (b := (Block.add (Block.part data41_8 2893 1186) (Block.part data41_9 0 1861))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_8 2893 1186 (by decide +kernel)) (Block.ok.part holds41_9 0 1861 (by decide +kernel)))

theorem holds40_11 : Block.ok 8 data40_11 :=
  Block.pass (b := (Block.add (Block.part data41_7 3909 170) (Block.part data41_8 0 2893))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_7 3909 170 (by decide +kernel)) (Block.ok.part holds41_8 0 2893 (by decide +kernel)))

theorem holds40_10 : Block.ok 8 data40_10 :=
  Block.pass (b := (Block.part data41_7 815 3094)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_7 815 3094 (by decide +kernel))

theorem holds40_9 : Block.ok 8 data40_9 :=
  Block.pass (b := (Block.add (Block.part data41_6 1868 2211) (Block.part data41_7 0 815))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_6 1868 2211 (by decide +kernel)) (Block.ok.part holds41_7 0 815 (by decide +kernel)))

theorem holds40_8 : Block.ok 8 data40_8 :=
  Block.pass (b := (Block.add (Block.part data41_5 2979 1100) (Block.part data41_6 0 1868))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_5 2979 1100 (by decide +kernel)) (Block.ok.part holds41_6 0 1868 (by decide +kernel)))

theorem holds40_7 : Block.ok 8 data40_7 :=
  Block.pass (b := (Block.part data41_5 76 2903)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_5 76 2903 (by decide +kernel))

theorem holds40_6 : Block.ok 8 data40_6 :=
  Block.pass (b := (Block.add (Block.part data41_4 1179 2900) (Block.part data41_5 0 76))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_4 1179 2900 (by decide +kernel)) (Block.ok.part holds41_5 0 76 (by decide +kernel)))

theorem holds40_5 : Block.ok 8 data40_5 :=
  Block.pass (b := (Block.add (Block.part data41_3 2353 1726) (Block.part data41_4 0 1179))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_3 2353 1726 (by decide +kernel)) (Block.ok.part holds41_4 0 1179 (by decide +kernel)))

theorem holds40_4 : Block.ok 8 data40_4 :=
  Block.pass (b := (Block.add (Block.part data41_2 3578 501) (Block.part data41_3 0 2353))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_2 3578 501 (by decide +kernel)) (Block.ok.part holds41_3 0 2353 (by decide +kernel)))
