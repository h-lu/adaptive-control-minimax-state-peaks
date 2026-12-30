module

public import PeakReview.Proofs.Edge16S102.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,583 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_35 580 3446) (Block.part data22_36 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 580 3446 (by decide +kernel)) (Block.ok.part holds22_36 0 1073 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_34 94 3932) (Block.part data22_35 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 94 3932 (by decide +kernel)) (Block.ok.part holds22_35 0 580 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 3597 429) (Block.add data22_33 (Block.part data22_34 0 94)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3597 429 (by decide +kernel)) (Block.ok.add holds22_33 (Block.ok.part holds22_34 0 94 (by decide +kernel))))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 3145 881) (Block.part data22_32 0 3597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3145 881 (by decide +kernel)) (Block.ok.part holds22_32 0 3597 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 2814 1211) (Block.part data22_31 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 2814 1211 (by decide +kernel)) (Block.ok.part holds22_31 0 3145 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_29 2539 1487) (Block.part data22_30 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2539 1487 (by decide +kernel)) (Block.ok.part holds22_30 0 2814 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_28 2302 1724) (Block.part data22_29 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2302 1724 (by decide +kernel)) (Block.ok.part holds22_29 0 2539 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_27 2154 1872) (Block.part data22_28 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2154 1872 (by decide +kernel)) (Block.ok.part holds22_28 0 2302 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_26 2080 1945) (Block.part data22_27 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 2080 1945 (by decide +kernel)) (Block.ok.part holds22_27 0 2154 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 2007 2019) (Block.part data22_26 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 2007 2019 (by decide +kernel)) (Block.ok.part holds22_26 0 2080 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_24 2109 1917) (Block.part data22_25 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2109 1917 (by decide +kernel)) (Block.ok.part holds22_25 0 2007 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_23 2239 1787) (Block.part data22_24 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2239 1787 (by decide +kernel)) (Block.ok.part holds22_24 0 2109 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_22 2517 1508) (Block.part data22_23 0 2239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2517 1508 (by decide +kernel)) (Block.ok.part holds22_23 0 2239 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_21 2781 1245) (Block.part data22_22 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 2781 1245 (by decide +kernel)) (Block.ok.part holds22_22 0 2517 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_20 3029 997) (Block.part data22_21 0 2781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3029 997 (by decide +kernel)) (Block.ok.part holds22_21 0 2781 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_19 3420 606) (Block.part data22_20 0 3029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3420 606 (by decide +kernel)) (Block.ok.part holds22_20 0 3029 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 3831 194) (Block.part data22_19 0 3420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3831 194 (by decide +kernel)) (Block.ok.part holds22_19 0 3420 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_18 388 3443)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_18 388 3443 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 893 3133) (Block.part data22_18 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 893 3133 (by decide +kernel)) (Block.ok.part holds22_18 0 388 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 1519 2507) (Block.part data22_17 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1519 2507 (by decide +kernel)) (Block.ok.part holds22_17 0 893 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 2231 1794) (Block.part data22_16 0 1519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2231 1794 (by decide +kernel)) (Block.ok.part holds22_16 0 1519 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 2904 1122) (Block.part data22_15 0 2231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2904 1122 (by decide +kernel)) (Block.ok.part holds22_15 0 2231 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 3535 491) (Block.part data22_14 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3535 491 (by decide +kernel)) (Block.ok.part holds22_14 0 2904 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_13 225 3310)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 225 3310 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 895 3131) (Block.part data22_13 0 225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 895 3131 (by decide +kernel)) (Block.ok.part holds22_13 0 225 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 1719 2306) (Block.part data22_12 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1719 2306 (by decide +kernel)) (Block.ok.part holds22_12 0 895 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 2493 1533) (Block.part data22_11 0 1719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2493 1533 (by decide +kernel)) (Block.ok.part holds22_11 0 1719 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 3082 944) (Block.part data22_10 0 2493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3082 944 (by decide +kernel)) (Block.ok.part holds22_10 0 2493 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3562 464) (Block.part data22_9 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3562 464 (by decide +kernel)) (Block.ok.part holds22_9 0 3082 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 4010 15) (Block.part data22_8 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 4010 15 (by decide +kernel)) (Block.ok.part holds22_8 0 3562 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_7 408 3602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 408 3602 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 875 3151) (Block.part data22_7 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 875 3151 (by decide +kernel)) (Block.ok.part holds22_7 0 408 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1461 2565) (Block.part data22_6 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1461 2565 (by decide +kernel)) (Block.ok.part holds22_6 0 875 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2124 1902) (Block.part data22_5 0 1461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2124 1902 (by decide +kernel)) (Block.ok.part holds22_5 0 1461 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2745 1280) (Block.part data22_4 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2745 1280 (by decide +kernel)) (Block.ok.part holds22_4 0 2124 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3188 838) (Block.part data22_3 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3188 838 (by decide +kernel)) (Block.ok.part holds22_3 0 2745 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3579 447) (Block.part data22_2 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3579 447 (by decide +kernel)) (Block.ok.part holds22_2 0 3188 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3840 185) (Block.part data22_1 0 3579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3840 185 (by decide +kernel)) (Block.ok.part holds22_1 0 3579 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3840 (by decide +kernel))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.part data21_49 85 3880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_49 85 3880 (by decide +kernel))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_47 3902 62) (Block.add data21_48 (Block.part data21_49 0 85)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3902 62 (by decide +kernel)) (Block.ok.add holds21_48 (Block.ok.part holds21_49 0 85 (by decide +kernel))))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_46 3622 343) (Block.part data21_47 0 3902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3622 343 (by decide +kernel)) (Block.ok.part holds21_47 0 3902 (by decide +kernel)))
