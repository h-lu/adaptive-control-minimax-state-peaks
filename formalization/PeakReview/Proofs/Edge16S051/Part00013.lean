module

public import PeakReview.Proofs.Edge16S051.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,851 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_5 3504 484) (Block.add Edge16S051S001.data0_6 (Block.part Edge16S051S001.data0_7 0 661)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_5 3504 484 (by decide +kernel)) (Block.ok.add Edge16S051S001.holds0_6 (Block.ok.part Edge16S051S001.holds0_7 0 661 (by decide +kernel))))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_4 2348 1640) (Block.part Edge16S051S001.data0_5 0 3504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_4 2348 1640 (by decide +kernel)) (Block.ok.part Edge16S051S001.holds0_5 0 3504 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_3 1133 2855) (Block.part Edge16S051S001.data0_4 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_3 1133 2855 (by decide +kernel)) (Block.ok.part Edge16S051S001.holds0_4 0 2348 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_1 3861 127) (Block.add Edge16S051S001.data0_2 (Block.part Edge16S051S001.data0_3 0 1133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_1 3861 127 (by decide +kernel)) (Block.ok.add Edge16S051S001.holds0_2 (Block.ok.part Edge16S051S001.holds0_3 0 1133 (by decide +kernel))))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_0 2669 1318) (Block.part Edge16S051S001.data0_1 0 3861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_0 2669 1318 (by decide +kernel)) (Block.ok.part Edge16S051S001.holds0_1 0 3861 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_10 1408 2580) (Block.part Edge16S051S001.data0_0 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_10 1408 2580 (by decide +kernel)) (Block.ok.part Edge16S051S001.holds0_0 0 2669 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_9 109 3879) (Block.part Edge16S051S000.data0_10 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_9 109 3879 (by decide +kernel)) (Block.ok.part Edge16S051S000.holds0_10 0 1408 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_7 2963 1025) (Block.add Edge16S051S000.data0_8 (Block.part Edge16S051S000.data0_9 0 109)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_7 2963 1025 (by decide +kernel)) (Block.ok.add Edge16S051S000.holds0_8 (Block.ok.part Edge16S051S000.holds0_9 0 109 (by decide +kernel))))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_6 1883 2105) (Block.part Edge16S051S000.data0_7 0 2963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_6 1883 2105 (by decide +kernel)) (Block.ok.part Edge16S051S000.holds0_7 0 2963 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_5 908 3080) (Block.part Edge16S051S000.data0_6 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_5 908 3080 (by decide +kernel)) (Block.ok.part Edge16S051S000.holds0_6 0 1883 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_3 3812 176) (Block.add Edge16S051S000.data0_4 (Block.part Edge16S051S000.data0_5 0 908)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_3 3812 176 (by decide +kernel)) (Block.ok.add Edge16S051S000.holds0_4 (Block.ok.part Edge16S051S000.holds0_5 0 908 (by decide +kernel))))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_2 2678 1310) (Block.part Edge16S051S000.data0_3 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_2 2678 1310 (by decide +kernel)) (Block.ok.part Edge16S051S000.holds0_3 0 3812 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S000.data0_1 1435 2553) (Block.part Edge16S051S000.data0_2 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S000.holds0_1 1435 2553 (by decide +kernel)) (Block.ok.part Edge16S051S000.holds0_2 0 2678 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add Edge16S051S000.data0_0 (Block.part Edge16S051S000.data0_1 0 1435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S051S000.holds0_0 (Block.ok.part Edge16S051S000.holds0_1 0 1435 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_54 3691 287) data24_55)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_54 3691 287 (by decide +kernel)) holds24_55)

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_53 3413 565) (Block.part data24_54 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_53 3413 565 (by decide +kernel)) (Block.ok.part holds24_54 0 3691 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_52 3369 610) (Block.part data24_53 0 3413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_52 3369 610 (by decide +kernel)) (Block.ok.part holds24_53 0 3413 (by decide +kernel)))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_51 3444 534) (Block.part data24_52 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 3444 534 (by decide +kernel)) (Block.ok.part holds24_52 0 3369 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_50 3471 507) (Block.part data24_51 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_50 3471 507 (by decide +kernel)) (Block.ok.part holds24_51 0 3444 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_49 3316 662) (Block.part data24_50 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_49 3316 662 (by decide +kernel)) (Block.ok.part holds24_50 0 3471 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_48 3181 798) (Block.part data24_49 0 3316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 3181 798 (by decide +kernel)) (Block.ok.part holds24_49 0 3316 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_47 3022 956) (Block.part data24_48 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 3022 956 (by decide +kernel)) (Block.ok.part holds24_48 0 3181 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_46 2868 1110) (Block.part data24_47 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 2868 1110 (by decide +kernel)) (Block.ok.part holds24_47 0 3022 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_45 2747 1231) (Block.part data24_46 0 2868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_45 2747 1231 (by decide +kernel)) (Block.ok.part holds24_46 0 2868 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_44 2546 1433) (Block.part data24_45 0 2747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 2546 1433 (by decide +kernel)) (Block.ok.part holds24_45 0 2747 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_43 2445 1533) (Block.part data24_44 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 2445 1533 (by decide +kernel)) (Block.ok.part holds24_44 0 2546 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_42 2460 1518) (Block.part data24_43 0 2445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 2460 1518 (by decide +kernel)) (Block.ok.part holds24_43 0 2445 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_41 2386 1593) (Block.part data24_42 0 2460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 2386 1593 (by decide +kernel)) (Block.ok.part holds24_42 0 2460 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_40 2377 1601) (Block.part data24_41 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 2377 1601 (by decide +kernel)) (Block.ok.part holds24_41 0 2386 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 2206 1772) (Block.part data24_40 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 2206 1772 (by decide +kernel)) (Block.ok.part holds24_40 0 2377 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_38 2259 1719) (Block.part data24_39 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 2259 1719 (by decide +kernel)) (Block.ok.part holds24_39 0 2206 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_37 1992 1987) (Block.part data24_38 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 1992 1987 (by decide +kernel)) (Block.ok.part holds24_38 0 2259 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_36 1602 2376) (Block.part data24_37 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 1602 2376 (by decide +kernel)) (Block.ok.part holds24_37 0 1992 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_35 1261 2717) (Block.part data24_36 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 1261 2717 (by decide +kernel)) (Block.ok.part holds24_36 0 1602 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_34 934 3044) (Block.part data24_35 0 1261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 934 3044 (by decide +kernel)) (Block.ok.part holds24_35 0 1261 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_33 566 3413) (Block.part data24_34 0 934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 566 3413 (by decide +kernel)) (Block.ok.part holds24_34 0 934 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_32 175 3803) (Block.part data24_33 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 175 3803 (by decide +kernel)) (Block.ok.part holds24_33 0 566 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_30 3913 65) (Block.add data24_31 (Block.part data24_32 0 175)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 3913 65 (by decide +kernel)) (Block.ok.add holds24_31 (Block.ok.part holds24_32 0 175 (by decide +kernel))))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_29 3603 376) (Block.part data24_30 0 3913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 3603 376 (by decide +kernel)) (Block.ok.part holds24_30 0 3913 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_28 3318 660) (Block.part data24_29 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 3318 660 (by decide +kernel)) (Block.ok.part holds24_29 0 3603 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_27 3011 967) (Block.part data24_28 0 3318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3011 967 (by decide +kernel)) (Block.ok.part holds24_28 0 3318 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_26 2833 1146) (Block.part data24_27 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 2833 1146 (by decide +kernel)) (Block.ok.part holds24_27 0 3011 (by decide +kernel)))
