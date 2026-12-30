module

public import PeakReview.Proofs.Edge16S110S014.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,377 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 48 3898) (Block.part data8_3 0 162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 48 3898 (by decide +kernel)) (Block.ok.part holds8_3 0 162 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 46 3899) (Block.part data8_2 0 48))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 46 3899 (by decide +kernel)) (Block.ok.part holds8_2 0 48 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 46))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 46 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_36 2622 1308) data7_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_36 2622 1308 (by decide +kernel)) holds7_37)

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_35 1377 2553) (Block.part data7_36 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 1377 2553 (by decide +kernel)) (Block.ok.part holds7_36 0 2622 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_33 3907 23) (Block.add data7_34 (Block.part data7_35 0 1377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 3907 23 (by decide +kernel)) (Block.ok.add holds7_34 (Block.ok.part holds7_35 0 1377 (by decide +kernel))))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_32 2757 1173) (Block.part data7_33 0 3907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 2757 1173 (by decide +kernel)) (Block.ok.part holds7_33 0 3907 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_31 1648 2282) (Block.part data7_32 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 1648 2282 (by decide +kernel)) (Block.ok.part holds7_32 0 2757 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_30 470 3460) (Block.part data7_31 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 470 3460 (by decide +kernel)) (Block.ok.part holds7_31 0 1648 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_28 3171 760) (Block.add data7_29 (Block.part data7_30 0 470)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3171 760 (by decide +kernel)) (Block.ok.add holds7_29 (Block.ok.part holds7_30 0 470 (by decide +kernel))))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_27 2136 1794) (Block.part data7_28 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2136 1794 (by decide +kernel)) (Block.ok.part holds7_28 0 3171 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_26 1110 2820) (Block.part data7_27 0 2136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 1110 2820 (by decide +kernel)) (Block.ok.part holds7_27 0 2136 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_25 9 3921) (Block.part data7_26 0 1110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 9 3921 (by decide +kernel)) (Block.ok.part holds7_26 0 1110 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_23 2803 1127) (Block.add data7_24 (Block.part data7_25 0 9)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 2803 1127 (by decide +kernel)) (Block.ok.add holds7_24 (Block.ok.part holds7_25 0 9 (by decide +kernel))))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_22 1708 2222) (Block.part data7_23 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 1708 2222 (by decide +kernel)) (Block.ok.part holds7_23 0 2803 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_21 618 3312) (Block.part data7_22 0 1708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 618 3312 (by decide +kernel)) (Block.ok.part holds7_22 0 1708 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_19 3548 382) (Block.add data7_20 (Block.part data7_21 0 618)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 3548 382 (by decide +kernel)) (Block.ok.add holds7_20 (Block.ok.part holds7_21 0 618 (by decide +kernel))))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_18 2562 1369) (Block.part data7_19 0 3548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 2562 1369 (by decide +kernel)) (Block.ok.part holds7_19 0 3548 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_17 1477 2453) (Block.part data7_18 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1477 2453 (by decide +kernel)) (Block.ok.part holds7_18 0 2562 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_16 516 3414) (Block.part data7_17 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 516 3414 (by decide +kernel)) (Block.ok.part holds7_17 0 1477 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_14 3483 447) (Block.add data7_15 (Block.part data7_16 0 516)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3483 447 (by decide +kernel)) (Block.ok.add holds7_15 (Block.ok.part holds7_16 0 516 (by decide +kernel))))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_13 2543 1387) (Block.part data7_14 0 3483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2543 1387 (by decide +kernel)) (Block.ok.part holds7_14 0 3483 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_12 1601 2329) (Block.part data7_13 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1601 2329 (by decide +kernel)) (Block.ok.part holds7_13 0 2543 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_11 725 3205) (Block.part data7_12 0 1601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 725 3205 (by decide +kernel)) (Block.ok.part holds7_12 0 1601 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_9 3844 87) (Block.add data7_10 (Block.part data7_11 0 725)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3844 87 (by decide +kernel)) (Block.ok.add holds7_10 (Block.ok.part holds7_11 0 725 (by decide +kernel))))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_8 2868 1062) (Block.part data7_9 0 3844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2868 1062 (by decide +kernel)) (Block.ok.part holds7_9 0 3844 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_7 1810 2120) (Block.part data7_8 0 2868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1810 2120 (by decide +kernel)) (Block.ok.part holds7_8 0 2868 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_6 857 3073) (Block.part data7_7 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 857 3073 (by decide +kernel)) (Block.ok.part holds7_7 0 1810 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 3752 178) (Block.add data7_5 (Block.part data7_6 0 857)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3752 178 (by decide +kernel)) (Block.ok.add holds7_5 (Block.ok.part holds7_6 0 857 (by decide +kernel))))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 2830 1100) (Block.part data7_4 0 3752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2830 1100 (by decide +kernel)) (Block.ok.part holds7_4 0 3752 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1832 2098) (Block.part data7_3 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1832 2098 (by decide +kernel)) (Block.ok.part holds7_3 0 2830 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 906 3024) (Block.part data7_2 0 1832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 906 3024 (by decide +kernel)) (Block.ok.part holds7_2 0 1832 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 906 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_28 2160 1803) data6_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 2160 1803 (by decide +kernel)) holds6_29)

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_27 498 3465) (Block.part data6_28 0 2160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 498 3465 (by decide +kernel)) (Block.ok.part holds6_28 0 2160 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_25 2887 1076) (Block.add data6_26 (Block.part data6_27 0 498)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2887 1076 (by decide +kernel)) (Block.ok.add holds6_26 (Block.ok.part holds6_27 0 498 (by decide +kernel))))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_24 1267 2696) (Block.part data6_25 0 2887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 1267 2696 (by decide +kernel)) (Block.ok.part holds6_25 0 2887 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_22 3787 176) (Block.add data6_23 (Block.part data6_24 0 1267)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3787 176 (by decide +kernel)) (Block.ok.add holds6_23 (Block.ok.part holds6_24 0 1267 (by decide +kernel))))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_21 2342 1621) (Block.part data6_22 0 3787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2342 1621 (by decide +kernel)) (Block.ok.part holds6_22 0 3787 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_20 973 2990) (Block.part data6_21 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 973 2990 (by decide +kernel)) (Block.ok.part holds6_21 0 2342 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_18 3508 455) (Block.add data6_19 (Block.part data6_20 0 973)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3508 455 (by decide +kernel)) (Block.ok.add holds6_19 (Block.ok.part holds6_20 0 973 (by decide +kernel))))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_17 2194 1769) (Block.part data6_18 0 3508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2194 1769 (by decide +kernel)) (Block.ok.part holds6_18 0 3508 (by decide +kernel)))
