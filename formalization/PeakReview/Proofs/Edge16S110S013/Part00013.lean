module

public import PeakReview.Proofs.Edge16S110S013.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,453 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 3440 499) (Block.part data10_3 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3440 499 (by decide +kernel)) (Block.ok.part holds10_3 0 1514 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 1559 1881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1559 1881 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3502 437) (Block.part data10_2 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3502 437 (by decide +kernel)) (Block.ok.part holds10_2 0 1559 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1711 1791)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1711 1791 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3843 96) (Block.part data10_1 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3843 96 (by decide +kernel)) (Block.ok.part holds10_1 0 1711 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 2003 1840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 2003 1840 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2003 (by decide +kernel))

theorem holds8_38 : Block.ok 16 data8_38 :=
  Block.pass (b := (Block.part data9_27 1015 2925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_27 1015 2925 (by decide +kernel))

theorem holds8_37 : Block.ok 16 data8_37 :=
  Block.pass (b := (Block.add (Block.part data9_26 2123 1817) (Block.part data9_27 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 2123 1817 (by decide +kernel)) (Block.ok.part holds9_27 0 1015 (by decide +kernel)))

theorem holds8_36 : Block.ok 16 data8_36 :=
  Block.pass (b := (Block.add (Block.part data9_25 3250 690) (Block.part data9_26 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 3250 690 (by decide +kernel)) (Block.ok.part holds9_26 0 2123 (by decide +kernel)))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.part data9_25 267 2983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_25 267 2983 (by decide +kernel))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.add (Block.part data9_24 1072 2868) (Block.part data9_25 0 267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 1072 2868 (by decide +kernel)) (Block.ok.part holds9_25 0 267 (by decide +kernel)))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_23 2039 1900) (Block.part data9_24 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 2039 1900 (by decide +kernel)) (Block.ok.part holds9_24 0 1072 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_22 3029 911) (Block.part data9_23 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 3029 911 (by decide +kernel)) (Block.ok.part holds9_23 0 2039 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_22 121 2908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_22 121 2908 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_21 1081 2859) (Block.part data9_22 0 121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 1081 2859 (by decide +kernel)) (Block.ok.part holds9_22 0 121 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_20 2234 1706) (Block.part data9_21 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 2234 1706 (by decide +kernel)) (Block.ok.part holds9_21 0 1081 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_19 3262 678) (Block.part data9_20 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 3262 678 (by decide +kernel)) (Block.ok.part holds9_20 0 2234 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_19 483 2779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 483 2779 (by decide +kernel))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_18 1557 2382) (Block.part data9_19 0 483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1557 2382 (by decide +kernel)) (Block.ok.part holds9_19 0 483 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_17 2651 1289) (Block.part data9_18 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2651 1289 (by decide +kernel)) (Block.ok.part holds9_18 0 1557 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_16 3771 169) (Block.part data9_17 0 2651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3771 169 (by decide +kernel)) (Block.ok.part holds9_17 0 2651 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_16 932 2839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 932 2839 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_15 2063 1877) (Block.part data9_16 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2063 1877 (by decide +kernel)) (Block.ok.part holds9_16 0 932 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_14 3205 734) (Block.part data9_15 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3205 734 (by decide +kernel)) (Block.ok.part holds9_15 0 2063 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.part data9_14 334 2871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 334 2871 (by decide +kernel))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_13 1449 2491) (Block.part data9_14 0 334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1449 2491 (by decide +kernel)) (Block.ok.part holds9_14 0 334 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 2637 1303) (Block.part data9_13 0 1449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2637 1303 (by decide +kernel)) (Block.ok.part holds9_13 0 1449 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 3689 251) (Block.part data9_12 0 2637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3689 251 (by decide +kernel)) (Block.ok.part holds9_12 0 2637 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_11 822 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 822 2867 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 1857 2083) (Block.part data9_11 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1857 2083 (by decide +kernel)) (Block.ok.part holds9_11 0 822 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 2905 1034) (Block.part data9_10 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2905 1034 (by decide +kernel)) (Block.ok.part holds9_10 0 1857 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 247 2658)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 247 2658 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 1458 2482) (Block.part data9_9 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1458 2482 (by decide +kernel)) (Block.ok.part holds9_9 0 247 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2603 1337) (Block.part data9_8 0 1458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2603 1337 (by decide +kernel)) (Block.ok.part holds9_8 0 1458 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 3783 157) (Block.part data9_7 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3783 157 (by decide +kernel)) (Block.ok.part holds9_7 0 2603 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_6 1054 2729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 1054 2729 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 2211 1729) (Block.part data9_6 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2211 1729 (by decide +kernel)) (Block.ok.part holds9_6 0 1054 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 3291 648) (Block.part data9_5 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3291 648 (by decide +kernel)) (Block.ok.part holds9_5 0 2211 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 458 2833)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 458 2833 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1715 2225) (Block.part data9_4 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1715 2225 (by decide +kernel)) (Block.ok.part holds9_4 0 458 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3001 939) (Block.part data9_3 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3001 939 (by decide +kernel)) (Block.ok.part holds9_3 0 1715 (by decide +kernel)))
