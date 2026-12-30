module

public import PeakReview.Proofs.Edge16S092.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,576 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_14 3248 742) (Block.part data24_15 0 3009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 3248 742 (by decide +kernel)) (Block.ok.part holds24_15 0 3009 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_13 3356 635) (Block.part data24_14 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3356 635 (by decide +kernel)) (Block.ok.part holds24_14 0 3248 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_12 3665 325) (Block.part data24_13 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3665 325 (by decide +kernel)) (Block.ok.part holds24_13 0 3356 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.part data24_12 252 3413)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_12 252 3413 (by decide +kernel))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_11 1095 2896) (Block.part data24_12 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1095 2896 (by decide +kernel)) (Block.ok.part holds24_12 0 252 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_10 1883 2107) (Block.part data24_11 0 1095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1883 2107 (by decide +kernel)) (Block.ok.part holds24_11 0 1095 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_9 2593 1398) (Block.part data24_10 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2593 1398 (by decide +kernel)) (Block.ok.part holds24_10 0 1883 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_8 3368 622) (Block.part data24_9 0 2593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3368 622 (by decide +kernel)) (Block.ok.part holds24_9 0 2593 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.part data24_8 290 3078)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 290 3078 (by decide +kernel))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 1177 2814) (Block.part data24_8 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1177 2814 (by decide +kernel)) (Block.ok.part holds24_8 0 290 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 1994 1996) (Block.part data24_7 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1994 1996 (by decide +kernel)) (Block.ok.part holds24_7 0 1177 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 2762 1229) (Block.part data24_6 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2762 1229 (by decide +kernel)) (Block.ok.part holds24_6 0 1994 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 3660 330) (Block.part data24_5 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3660 330 (by decide +kernel)) (Block.ok.part holds24_5 0 2762 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_4 505 3155)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 505 3155 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1235 2756) (Block.part data24_4 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1235 2756 (by decide +kernel)) (Block.ok.part holds24_4 0 505 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1888 2102) (Block.part data24_3 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1888 2102 (by decide +kernel)) (Block.ok.part holds24_3 0 1235 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2535 1456) (Block.part data24_2 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2535 1456 (by decide +kernel)) (Block.ok.part holds24_2 0 1888 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3319 671) (Block.part data24_1 0 2535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3319 671 (by decide +kernel)) (Block.ok.part holds24_1 0 2535 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3319)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3319 (by decide +kernel))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_49 3340 625) data23_50)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 3340 625 (by decide +kernel)) holds23_50)

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_48 2864 1100) (Block.part data23_49 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 2864 1100 (by decide +kernel)) (Block.ok.part holds23_49 0 3340 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_47 2512 1453) (Block.part data23_48 0 2864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 2512 1453 (by decide +kernel)) (Block.ok.part holds23_48 0 2864 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_46 2157 1807) (Block.part data23_47 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 2157 1807 (by decide +kernel)) (Block.ok.part holds23_47 0 2512 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_45 1805 2160) (Block.part data23_46 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 1805 2160 (by decide +kernel)) (Block.ok.part holds23_46 0 2157 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_44 1555 2410) (Block.part data23_45 0 1805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 1555 2410 (by decide +kernel)) (Block.ok.part holds23_45 0 1805 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_43 1339 2625) (Block.part data23_44 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 1339 2625 (by decide +kernel)) (Block.ok.part holds23_44 0 1555 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_42 1054 2911) (Block.part data23_43 0 1339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 1054 2911 (by decide +kernel)) (Block.ok.part holds23_43 0 1339 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_41 804 3160) (Block.part data23_42 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 804 3160 (by decide +kernel)) (Block.ok.part holds23_42 0 1054 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_40 563 3402) (Block.part data23_41 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 563 3402 (by decide +kernel)) (Block.ok.part holds23_41 0 804 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_39 355 3610) (Block.part data23_40 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 355 3610 (by decide +kernel)) (Block.ok.part holds23_40 0 563 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_38 248 3716) (Block.part data23_39 0 355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 248 3716 (by decide +kernel)) (Block.ok.part holds23_39 0 355 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_37 138 3827) (Block.part data23_38 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 138 3827 (by decide +kernel)) (Block.ok.part holds23_38 0 248 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_35 3946 19) (Block.add data23_36 (Block.part data23_37 0 138)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 3946 19 (by decide +kernel)) (Block.ok.add holds23_36 (Block.ok.part holds23_37 0 138 (by decide +kernel))))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_34 3743 221) (Block.part data23_35 0 3946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3743 221 (by decide +kernel)) (Block.ok.part holds23_35 0 3946 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_33 3599 366) (Block.part data23_34 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 3599 366 (by decide +kernel)) (Block.ok.part holds23_34 0 3743 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_32 3522 443) (Block.part data23_33 0 3599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 3522 443 (by decide +kernel)) (Block.ok.part holds23_33 0 3599 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_31 3539 425) (Block.part data23_32 0 3522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3539 425 (by decide +kernel)) (Block.ok.part holds23_32 0 3522 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_30 3545 420) (Block.part data23_31 0 3539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 3545 420 (by decide +kernel)) (Block.ok.part holds23_31 0 3539 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_29 3555 409) (Block.part data23_30 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 3555 409 (by decide +kernel)) (Block.ok.part holds23_30 0 3545 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_28 3259 706) (Block.part data23_29 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 3259 706 (by decide +kernel)) (Block.ok.part holds23_29 0 3555 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_27 2995 970) (Block.part data23_28 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2995 970 (by decide +kernel)) (Block.ok.part holds23_28 0 3259 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_26 2662 1302) (Block.part data23_27 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2662 1302 (by decide +kernel)) (Block.ok.part holds23_27 0 2995 (by decide +kernel)))
