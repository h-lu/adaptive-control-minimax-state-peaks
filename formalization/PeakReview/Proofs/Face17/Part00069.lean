module

public import PeakReview.Proofs.Face17.Part00062

/-! Terminal root 17. The kernel checks every transition on 147,694 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_18 : Block.ok 17 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 1498 2017) (Block.part data23_18 0 1348))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 1498 2017 (by decide +kernel)) (Block.ok.part holds23_18 0 1348 (by decide +kernel)))

theorem holds22_17 : Block.ok 17 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 1701 1814) (Block.part data23_17 0 1498))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1701 1814 (by decide +kernel)) (Block.ok.part holds23_17 0 1498 (by decide +kernel)))

theorem holds22_16 : Block.ok 17 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 1828 1686) (Block.part data23_16 0 1701))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1828 1686 (by decide +kernel)) (Block.ok.part holds23_16 0 1701 (by decide +kernel)))

theorem holds22_15 : Block.ok 17 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 1872 1643) (Block.part data23_15 0 1828))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1872 1643 (by decide +kernel)) (Block.ok.part holds23_15 0 1828 (by decide +kernel)))

theorem holds22_14 : Block.ok 17 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 1996 1518) (Block.part data23_14 0 1872))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1996 1518 (by decide +kernel)) (Block.ok.part holds23_14 0 1872 (by decide +kernel)))

theorem holds22_13 : Block.ok 17 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 2081 1434) (Block.part data23_13 0 1996))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2081 1434 (by decide +kernel)) (Block.ok.part holds23_13 0 1996 (by decide +kernel)))

theorem holds22_12 : Block.ok 17 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 2239 1275) (Block.part data23_12 0 2081))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2239 1275 (by decide +kernel)) (Block.ok.part holds23_12 0 2081 (by decide +kernel)))

theorem holds22_11 : Block.ok 17 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 2242 1273) (Block.part data23_11 0 2239))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2242 1273 (by decide +kernel)) (Block.ok.part holds23_11 0 2239 (by decide +kernel)))

theorem holds22_10 : Block.ok 17 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 2288 1226) (Block.part data23_10 0 2242))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2288 1226 (by decide +kernel)) (Block.ok.part holds23_10 0 2242 (by decide +kernel)))

theorem holds22_9 : Block.ok 17 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 2462 1053) (Block.part data23_9 0 2288))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2462 1053 (by decide +kernel)) (Block.ok.part holds23_9 0 2288 (by decide +kernel)))

theorem holds22_8 : Block.ok 17 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 2718 797) (Block.part data23_8 0 2462))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2718 797 (by decide +kernel)) (Block.ok.part holds23_8 0 2462 (by decide +kernel)))

theorem holds22_7 : Block.ok 17 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 2861 653) (Block.part data23_7 0 2718))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2861 653 (by decide +kernel)) (Block.ok.part holds23_7 0 2718 (by decide +kernel)))

theorem holds22_6 : Block.ok 17 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2936 579) (Block.part data23_6 0 2861))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2936 579 (by decide +kernel)) (Block.ok.part holds23_6 0 2861 (by decide +kernel)))

theorem holds22_5 : Block.ok 17 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 3014 500) (Block.part data23_5 0 2936))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3014 500 (by decide +kernel)) (Block.ok.part holds23_5 0 2936 (by decide +kernel)))

theorem holds22_4 : Block.ok 17 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2993 522) (Block.part data23_4 0 3014))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2993 522 (by decide +kernel)) (Block.ok.part holds23_4 0 3014 (by decide +kernel)))

theorem holds22_3 : Block.ok 17 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3116 398) (Block.part data23_3 0 2993))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3116 398 (by decide +kernel)) (Block.ok.part holds23_3 0 2993 (by decide +kernel)))

theorem holds22_2 : Block.ok 17 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3214 301) (Block.part data23_2 0 3116))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3214 301 (by decide +kernel)) (Block.ok.part holds23_2 0 3116 (by decide +kernel)))

theorem holds22_1 : Block.ok 17 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3275 239) (Block.part data23_1 0 3214))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3275 239 (by decide +kernel)) (Block.ok.part holds23_1 0 3214 (by decide +kernel)))

theorem holds22_0 : Block.ok 17 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3275)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3275 (by decide +kernel))

theorem holds21_22 : Block.ok 17 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_24 3090 437) data22_25)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3090 437 (by decide +kernel)) holds22_25)

theorem holds21_21 : Block.ok 17 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_23 2568 958) (Block.part data22_24 0 3090))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2568 958 (by decide +kernel)) (Block.ok.part holds22_24 0 3090 (by decide +kernel)))

theorem holds21_20 : Block.ok 17 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_22 1965 1562) (Block.part data22_23 0 2568))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1965 1562 (by decide +kernel)) (Block.ok.part holds22_23 0 2568 (by decide +kernel)))

theorem holds21_19 : Block.ok 17 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_21 1407 2120) (Block.part data22_22 0 1965))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1407 2120 (by decide +kernel)) (Block.ok.part holds22_22 0 1965 (by decide +kernel)))

theorem holds21_18 : Block.ok 17 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_20 714 2812) (Block.part data22_21 0 1407))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 714 2812 (by decide +kernel)) (Block.ok.part holds22_21 0 1407 (by decide +kernel)))

theorem holds21_17 : Block.ok 17 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_18 3474 53) (Block.add data22_19 (Block.part data22_20 0 714)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3474 53 (by decide +kernel)) (Block.ok.add holds22_19 (Block.ok.part holds22_20 0 714 (by decide +kernel))))

theorem holds21_16 : Block.ok 17 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_17 2756 770) (Block.part data22_18 0 3474))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2756 770 (by decide +kernel)) (Block.ok.part holds22_18 0 3474 (by decide +kernel)))

theorem holds21_15 : Block.ok 17 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_16 2316 1211) (Block.part data22_17 0 2756))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2316 1211 (by decide +kernel)) (Block.ok.part holds22_17 0 2756 (by decide +kernel)))

theorem holds21_14 : Block.ok 17 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_15 1889 1638) (Block.part data22_16 0 2316))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1889 1638 (by decide +kernel)) (Block.ok.part holds22_16 0 2316 (by decide +kernel)))

theorem holds21_13 : Block.ok 17 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_14 1524 2002) (Block.part data22_15 0 1889))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1524 2002 (by decide +kernel)) (Block.ok.part holds22_15 0 1889 (by decide +kernel)))

theorem holds21_12 : Block.ok 17 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_13 812 2715) (Block.part data22_14 0 1524))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 812 2715 (by decide +kernel)) (Block.ok.part holds22_14 0 1524 (by decide +kernel)))

theorem holds21_11 : Block.ok 17 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_12 89 3438) (Block.part data22_13 0 812))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 89 3438 (by decide +kernel)) (Block.ok.part holds22_13 0 812 (by decide +kernel)))

theorem holds21_10 : Block.ok 17 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_10 2954 573) (Block.add data22_11 (Block.part data22_12 0 89)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2954 573 (by decide +kernel)) (Block.ok.add holds22_11 (Block.ok.part holds22_12 0 89 (by decide +kernel))))

theorem holds21_9 : Block.ok 17 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_9 2171 1356) (Block.part data22_10 0 2954))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2171 1356 (by decide +kernel)) (Block.ok.part holds22_10 0 2954 (by decide +kernel)))

theorem holds21_8 : Block.ok 17 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_8 1556 1970) (Block.part data22_9 0 2171))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1556 1970 (by decide +kernel)) (Block.ok.part holds22_9 0 2171 (by decide +kernel)))

theorem holds21_7 : Block.ok 17 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_7 1290 2237) (Block.part data22_8 0 1556))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1290 2237 (by decide +kernel)) (Block.ok.part holds22_8 0 1556 (by decide +kernel)))

theorem holds21_6 : Block.ok 17 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_6 1215 2312) (Block.part data22_7 0 1290))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1215 2312 (by decide +kernel)) (Block.ok.part holds22_7 0 1290 (by decide +kernel)))

theorem holds21_5 : Block.ok 17 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_5 1233 2293) (Block.part data22_6 0 1215))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1233 2293 (by decide +kernel)) (Block.ok.part holds22_6 0 1215 (by decide +kernel)))

theorem holds21_4 : Block.ok 17 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_4 783 2744) (Block.part data22_5 0 1233))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 783 2744 (by decide +kernel)) (Block.ok.part holds22_5 0 1233 (by decide +kernel)))

theorem holds21_3 : Block.ok 17 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_3 425 3102) (Block.part data22_4 0 783))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 425 3102 (by decide +kernel)) (Block.ok.part holds22_4 0 783 (by decide +kernel)))

theorem holds21_2 : Block.ok 17 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_2 202 3324) (Block.part data22_3 0 425))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 202 3324 (by decide +kernel)) (Block.ok.part holds22_3 0 425 (by decide +kernel)))

theorem holds21_1 : Block.ok 17 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3508 18) (Block.add data22_1 (Block.part data22_2 0 202)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3508 18 (by decide +kernel)) (Block.ok.add holds22_1 (Block.ok.part holds22_2 0 202 (by decide +kernel))))

theorem holds21_0 : Block.ok 17 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3508)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3508 (by decide +kernel))
