module

public import PeakReview.Proofs.Edge16S080.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,531 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_5 606 3216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 606 3216 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1417 2595) (Block.part data23_5 0 606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1417 2595 (by decide +kernel)) (Block.ok.part holds23_5 0 606 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2245 1766) (Block.part data23_4 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2245 1766 (by decide +kernel)) (Block.ok.part holds23_4 0 1417 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3071 941) (Block.part data23_3 0 2245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3071 941 (by decide +kernel)) (Block.ok.part holds23_3 0 2245 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3933 79) (Block.part data23_2 0 3071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3933 79 (by decide +kernel)) (Block.ok.part holds23_2 0 3071 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 1033 2900)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 1033 2900 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2419 1592) (Block.part data23_1 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2419 1592 (by decide +kernel)) (Block.ok.part holds23_1 0 1033 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2419)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2419 (by decide +kernel))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.part data22_45 428 3535)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_45 428 3535 (by decide +kernel))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_44 531 3431) (Block.part data22_45 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 531 3431 (by decide +kernel)) (Block.ok.part holds22_45 0 428 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_43 629 3333) (Block.part data22_44 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 629 3333 (by decide +kernel)) (Block.ok.part holds22_44 0 531 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_42 800 3163) (Block.part data22_43 0 629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 800 3163 (by decide +kernel)) (Block.ok.part holds22_43 0 629 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_41 900 3062) (Block.part data22_42 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 900 3062 (by decide +kernel)) (Block.ok.part holds22_42 0 800 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_40 1079 2883) (Block.part data22_41 0 900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 1079 2883 (by decide +kernel)) (Block.ok.part holds22_41 0 900 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_39 1187 2776) (Block.part data22_40 0 1079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 1187 2776 (by decide +kernel)) (Block.ok.part holds22_40 0 1079 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_38 1281 2681) (Block.part data22_39 0 1187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 1281 2681 (by decide +kernel)) (Block.ok.part holds22_39 0 1187 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_37 1328 2634) (Block.part data22_38 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 1328 2634 (by decide +kernel)) (Block.ok.part holds22_38 0 1281 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_36 1439 2524) (Block.part data22_37 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 1439 2524 (by decide +kernel)) (Block.ok.part holds22_37 0 1328 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_35 1522 2440) (Block.part data22_36 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 1522 2440 (by decide +kernel)) (Block.ok.part holds22_36 0 1439 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_34 1441 2521) (Block.part data22_35 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 1441 2521 (by decide +kernel)) (Block.ok.part holds22_35 0 1522 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_33 1465 2498) (Block.part data22_34 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 1465 2498 (by decide +kernel)) (Block.ok.part holds22_34 0 1441 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_32 1612 2350) (Block.part data22_33 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 1612 2350 (by decide +kernel)) (Block.ok.part holds22_33 0 1465 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_31 1782 2180) (Block.part data22_32 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1782 2180 (by decide +kernel)) (Block.ok.part holds22_32 0 1612 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_30 1973 1990) (Block.part data22_31 0 1782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1973 1990 (by decide +kernel)) (Block.ok.part holds22_31 0 1782 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_29 2124 1838) (Block.part data22_30 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2124 1838 (by decide +kernel)) (Block.ok.part holds22_30 0 1973 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_28 2381 1581) (Block.part data22_29 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2381 1581 (by decide +kernel)) (Block.ok.part holds22_29 0 2124 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_27 2586 1377) (Block.part data22_28 0 2381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2586 1377 (by decide +kernel)) (Block.ok.part holds22_28 0 2381 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_26 2910 1052) (Block.part data22_27 0 2586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 2910 1052 (by decide +kernel)) (Block.ok.part holds22_27 0 2586 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_25 3186 776) (Block.part data22_26 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3186 776 (by decide +kernel)) (Block.ok.part holds22_26 0 2910 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_24 3469 494) (Block.part data22_25 0 3186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3469 494 (by decide +kernel)) (Block.ok.part holds22_25 0 3186 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_23 3660 302) (Block.part data22_24 0 3469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3660 302 (by decide +kernel)) (Block.ok.part holds22_24 0 3469 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_22 3951 11) (Block.part data22_23 0 3660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3951 11 (by decide +kernel)) (Block.ok.part holds22_23 0 3660 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.part data22_22 186 3765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_22 186 3765 (by decide +kernel))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_21 432 3531) (Block.part data22_22 0 186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 432 3531 (by decide +kernel)) (Block.ok.part holds22_22 0 186 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_20 666 3296) (Block.part data22_21 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 666 3296 (by decide +kernel)) (Block.ok.part holds22_21 0 432 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_19 1014 2948) (Block.part data22_20 0 666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 1014 2948 (by decide +kernel)) (Block.ok.part holds22_20 0 666 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_18 1252 2711) (Block.part data22_19 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1252 2711 (by decide +kernel)) (Block.ok.part holds22_19 0 1014 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_17 1678 2284) (Block.part data22_18 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1678 2284 (by decide +kernel)) (Block.ok.part holds22_18 0 1252 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_16 2103 1859) (Block.part data22_17 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2103 1859 (by decide +kernel)) (Block.ok.part holds22_17 0 1678 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_15 2770 1193) (Block.part data22_16 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2770 1193 (by decide +kernel)) (Block.ok.part holds22_16 0 2103 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_14 3421 541) (Block.part data22_15 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3421 541 (by decide +kernel)) (Block.ok.part holds22_15 0 2770 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.part data22_14 109 3312)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 109 3312 (by decide +kernel))
