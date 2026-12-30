module

public import PeakReview.Proofs.Press8.Part00187

/-! Terminal root 8. The kernel checks every transition on 146,429 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_26 : Block.ok 8 data35_26 :=
  Block.pass (b := (Block.add (Block.part data36_29 3485 584) (Block.part data36_30 0 4033))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_29 3485 584 (by decide +kernel)) (Block.ok.part holds36_30 0 4033 (by decide +kernel)))

theorem holds35_25 : Block.ok 8 data35_25 :=
  Block.pass (b := (Block.add (Block.part data36_28 2937 1131) (Block.part data36_29 0 3485))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_28 2937 1131 (by decide +kernel)) (Block.ok.part holds36_29 0 3485 (by decide +kernel)))

theorem holds35_24 : Block.ok 8 data35_24 :=
  Block.pass (b := (Block.add (Block.part data36_27 2442 1626) (Block.part data36_28 0 2937))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_27 2442 1626 (by decide +kernel)) (Block.ok.part holds36_28 0 2937 (by decide +kernel)))

theorem holds35_23 : Block.ok 8 data35_23 :=
  Block.pass (b := (Block.add (Block.part data36_26 1861 2207) (Block.part data36_27 0 2442))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_26 1861 2207 (by decide +kernel)) (Block.ok.part holds36_27 0 2442 (by decide +kernel)))

theorem holds35_22 : Block.ok 8 data35_22 :=
  Block.pass (b := (Block.add (Block.part data36_25 1164 2905) (Block.part data36_26 0 1861))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_25 1164 2905 (by decide +kernel)) (Block.ok.part holds36_26 0 1861 (by decide +kernel)))

theorem holds35_21 : Block.ok 8 data35_21 :=
  Block.pass (b := (Block.add (Block.part data36_24 529 3539) (Block.part data36_25 0 1164))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_24 529 3539 (by decide +kernel)) (Block.ok.part holds36_25 0 1164 (by decide +kernel)))

theorem holds35_20 : Block.ok 8 data35_20 :=
  Block.pass (b := (Block.add (Block.part data36_22 3880 188) (Block.add data36_23 (Block.part data36_24 0 529)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_22 3880 188 (by decide +kernel)) (Block.ok.add holds36_23 (Block.ok.part holds36_24 0 529 (by decide +kernel))))

theorem holds35_19 : Block.ok 8 data35_19 :=
  Block.pass (b := (Block.add (Block.part data36_21 3270 799) (Block.part data36_22 0 3880))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_21 3270 799 (by decide +kernel)) (Block.ok.part holds36_22 0 3880 (by decide +kernel)))

theorem holds35_18 : Block.ok 8 data35_18 :=
  Block.pass (b := (Block.add (Block.part data36_20 2634 1434) (Block.part data36_21 0 3270))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_20 2634 1434 (by decide +kernel)) (Block.ok.part holds36_21 0 3270 (by decide +kernel)))

theorem holds35_17 : Block.ok 8 data35_17 :=
  Block.pass (b := (Block.add (Block.part data36_19 1987 2081) (Block.part data36_20 0 2634))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_19 1987 2081 (by decide +kernel)) (Block.ok.part holds36_20 0 2634 (by decide +kernel)))

theorem holds35_16 : Block.ok 8 data35_16 :=
  Block.pass (b := (Block.add (Block.part data36_18 1348 2720) (Block.part data36_19 0 1987))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_18 1348 2720 (by decide +kernel)) (Block.ok.part holds36_19 0 1987 (by decide +kernel)))

theorem holds35_15 : Block.ok 8 data35_15 :=
  Block.pass (b := (Block.add (Block.part data36_17 890 3178) (Block.part data36_18 0 1348))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_17 890 3178 (by decide +kernel)) (Block.ok.part holds36_18 0 1348 (by decide +kernel)))

theorem holds35_14 : Block.ok 8 data35_14 :=
  Block.pass (b := (Block.add (Block.part data36_16 398 3671) (Block.part data36_17 0 890))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_16 398 3671 (by decide +kernel)) (Block.ok.part holds36_17 0 890 (by decide +kernel)))

theorem holds35_13 : Block.ok 8 data35_13 :=
  Block.pass (b := (Block.add (Block.part data36_14 3861 207) (Block.add data36_15 (Block.part data36_16 0 398)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_14 3861 207 (by decide +kernel)) (Block.ok.add holds36_15 (Block.ok.part holds36_16 0 398 (by decide +kernel))))

theorem holds35_12 : Block.ok 8 data35_12 :=
  Block.pass (b := (Block.add (Block.part data36_13 3269 799) (Block.part data36_14 0 3861))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_13 3269 799 (by decide +kernel)) (Block.ok.part holds36_14 0 3861 (by decide +kernel)))

theorem holds35_11 : Block.ok 8 data35_11 :=
  Block.pass (b := (Block.add (Block.part data36_12 2706 1363) (Block.part data36_13 0 3269))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_12 2706 1363 (by decide +kernel)) (Block.ok.part holds36_13 0 3269 (by decide +kernel)))

theorem holds35_10 : Block.ok 8 data35_10 :=
  Block.pass (b := (Block.add (Block.part data36_11 2221 1847) (Block.part data36_12 0 2706))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_11 2221 1847 (by decide +kernel)) (Block.ok.part holds36_12 0 2706 (by decide +kernel)))

theorem holds35_9 : Block.ok 8 data35_9 :=
  Block.pass (b := (Block.add (Block.part data36_10 1637 2431) (Block.part data36_11 0 2221))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_10 1637 2431 (by decide +kernel)) (Block.ok.part holds36_11 0 2221 (by decide +kernel)))

theorem holds35_8 : Block.ok 8 data35_8 :=
  Block.pass (b := (Block.add (Block.part data36_9 999 3069) (Block.part data36_10 0 1637))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_9 999 3069 (by decide +kernel)) (Block.ok.part holds36_10 0 1637 (by decide +kernel)))

theorem holds35_7 : Block.ok 8 data35_7 :=
  Block.pass (b := (Block.add (Block.part data36_8 483 3586) (Block.part data36_9 0 999))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_8 483 3586 (by decide +kernel)) (Block.ok.part holds36_9 0 999 (by decide +kernel)))

theorem holds35_6 : Block.ok 8 data35_6 :=
  Block.pass (b := (Block.add (Block.part data36_6 3901 167) (Block.add data36_7 (Block.part data36_8 0 483)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_6 3901 167 (by decide +kernel)) (Block.ok.add holds36_7 (Block.ok.part holds36_8 0 483 (by decide +kernel))))

theorem holds35_5 : Block.ok 8 data35_5 :=
  Block.pass (b := (Block.add (Block.part data36_5 3316 752) (Block.part data36_6 0 3901))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_5 3316 752 (by decide +kernel)) (Block.ok.part holds36_6 0 3901 (by decide +kernel)))

theorem holds35_4 : Block.ok 8 data35_4 :=
  Block.pass (b := (Block.add (Block.part data36_4 2822 1247) (Block.part data36_5 0 3316))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_4 2822 1247 (by decide +kernel)) (Block.ok.part holds36_5 0 3316 (by decide +kernel)))

theorem holds35_3 : Block.ok 8 data35_3 :=
  Block.pass (b := (Block.add (Block.part data36_3 2108 1960) (Block.part data36_4 0 2822))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_3 2108 1960 (by decide +kernel)) (Block.ok.part holds36_4 0 2822 (by decide +kernel)))

theorem holds35_2 : Block.ok 8 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_2 1498 2570) (Block.part data36_3 0 2108))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_2 1498 2570 (by decide +kernel)) (Block.ok.part holds36_3 0 2108 (by decide +kernel)))

theorem holds35_1 : Block.ok 8 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_1 737 3331) (Block.part data36_2 0 1498))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_1 737 3331 (by decide +kernel)) (Block.ok.part holds36_2 0 1498 (by decide +kernel)))

theorem holds35_0 : Block.ok 8 data35_0 :=
  Block.pass (b := (Block.add data36_0 (Block.part data36_1 0 737))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds36_0 (Block.ok.part holds36_1 0 737 (by decide +kernel)))

theorem holds34_98 : Block.ok 8 data34_98 :=
  Block.pass (b := (Block.add (Block.part data35_114 3464 605) data35_115)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_114 3464 605 (by decide +kernel)) holds35_115)

theorem holds34_97 : Block.ok 8 data34_97 :=
  Block.pass (b := (Block.add (Block.part data35_113 2668 1401) (Block.part data35_114 0 3464))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_113 2668 1401 (by decide +kernel)) (Block.ok.part holds35_114 0 3464 (by decide +kernel)))

theorem holds34_96 : Block.ok 8 data34_96 :=
  Block.pass (b := (Block.add (Block.part data35_112 1960 2109) (Block.part data35_113 0 2668))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_112 1960 2109 (by decide +kernel)) (Block.ok.part holds35_113 0 2668 (by decide +kernel)))

theorem holds34_95 : Block.ok 8 data34_95 :=
  Block.pass (b := (Block.add (Block.part data35_111 1235 2834) (Block.part data35_112 0 1960))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_111 1235 2834 (by decide +kernel)) (Block.ok.part holds35_112 0 1960 (by decide +kernel)))

theorem holds34_94 : Block.ok 8 data34_94 :=
  Block.pass (b := (Block.add (Block.part data35_110 397 3672) (Block.part data35_111 0 1235))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_110 397 3672 (by decide +kernel)) (Block.ok.part holds35_111 0 1235 (by decide +kernel)))

theorem holds34_93 : Block.ok 8 data34_93 :=
  Block.pass (b := (Block.add (Block.part data35_108 3677 392) (Block.add data35_109 (Block.part data35_110 0 397)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_108 3677 392 (by decide +kernel)) (Block.ok.add holds35_109 (Block.ok.part holds35_110 0 397 (by decide +kernel))))

theorem holds34_92 : Block.ok 8 data34_92 :=
  Block.pass (b := (Block.add (Block.part data35_107 2844 1225) (Block.part data35_108 0 3677))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_107 2844 1225 (by decide +kernel)) (Block.ok.part holds35_108 0 3677 (by decide +kernel)))

theorem holds34_91 : Block.ok 8 data34_91 :=
  Block.pass (b := (Block.add (Block.part data35_106 1988 2081) (Block.part data35_107 0 2844))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_106 1988 2081 (by decide +kernel)) (Block.ok.part holds35_107 0 2844 (by decide +kernel)))

theorem holds34_90 : Block.ok 8 data34_90 :=
  Block.pass (b := (Block.add (Block.part data35_105 1203 2866) (Block.part data35_106 0 1988))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_105 1203 2866 (by decide +kernel)) (Block.ok.part holds35_106 0 1988 (by decide +kernel)))
