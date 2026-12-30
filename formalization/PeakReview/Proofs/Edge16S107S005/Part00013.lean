module

public import PeakReview.Proofs.Edge16S107S005.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,651 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2192 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.part data7_20 164 3702)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_20 164 3702 (by decide +kernel))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_19 403 3462) (Block.part data7_20 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 403 3462 (by decide +kernel)) (Block.ok.part holds7_20 0 164 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_18 586 3279) (Block.part data7_19 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 586 3279 (by decide +kernel)) (Block.ok.part holds7_19 0 403 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_17 694 3171) (Block.part data7_18 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 694 3171 (by decide +kernel)) (Block.ok.part holds7_18 0 586 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_16 886 2980) (Block.part data7_17 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 886 2980 (by decide +kernel)) (Block.ok.part holds7_17 0 694 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_15 1202 2663) (Block.part data7_16 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1202 2663 (by decide +kernel)) (Block.ok.part holds7_16 0 886 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_14 1502 2363) (Block.part data7_15 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1502 2363 (by decide +kernel)) (Block.ok.part holds7_15 0 1202 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_13 1767 2098) (Block.part data7_14 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1767 2098 (by decide +kernel)) (Block.ok.part holds7_14 0 1502 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 1933 1933) (Block.part data7_13 0 1767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1933 1933 (by decide +kernel)) (Block.ok.part holds7_13 0 1767 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 2157 1708) (Block.part data7_12 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2157 1708 (by decide +kernel)) (Block.ok.part holds7_12 0 1933 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_10 2501 1364) (Block.part data7_11 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2501 1364 (by decide +kernel)) (Block.ok.part holds7_11 0 2157 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 2805 1060) (Block.part data7_10 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2805 1060 (by decide +kernel)) (Block.ok.part holds7_10 0 2501 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 3080 786) (Block.part data7_9 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3080 786 (by decide +kernel)) (Block.ok.part holds7_9 0 2805 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 3438 427) (Block.part data7_8 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3438 427 (by decide +kernel)) (Block.ok.part holds7_8 0 3080 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3810 55) (Block.part data7_7 0 3438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3810 55 (by decide +kernel)) (Block.ok.part holds7_7 0 3438 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_6 358 3452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 358 3452 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 685 3180) (Block.part data7_6 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 685 3180 (by decide +kernel)) (Block.ok.part holds7_6 0 358 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 1129 2737) (Block.part data7_5 0 685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1129 2737 (by decide +kernel)) (Block.ok.part holds7_5 0 685 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1651 2214) (Block.part data7_4 0 1129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1651 2214 (by decide +kernel)) (Block.ok.part holds7_4 0 1129 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2102 1763) (Block.part data7_3 0 1651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2102 1763 (by decide +kernel)) (Block.ok.part holds7_3 0 1651 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2620 1245) (Block.part data7_2 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2620 1245 (by decide +kernel)) (Block.ok.part holds7_2 0 2102 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3166 699) (Block.part data7_1 0 2620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3166 699 (by decide +kernel)) (Block.ok.part holds7_1 0 2620 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3166)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3166 (by decide +kernel))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 3735 138) data6_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3735 138 (by decide +kernel)) holds6_22)

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 3590 284) (Block.part data6_21 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3590 284 (by decide +kernel)) (Block.ok.part holds6_21 0 3735 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 3477 396) (Block.part data6_20 0 3590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3477 396 (by decide +kernel)) (Block.ok.part holds6_20 0 3590 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 3342 531) (Block.part data6_19 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3342 531 (by decide +kernel)) (Block.ok.part holds6_19 0 3477 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 3066 808) (Block.part data6_18 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3066 808 (by decide +kernel)) (Block.ok.part holds6_18 0 3342 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 2666 1207) (Block.part data6_17 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2666 1207 (by decide +kernel)) (Block.ok.part holds6_17 0 3066 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 2232 1641) (Block.part data6_16 0 2666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2232 1641 (by decide +kernel)) (Block.ok.part holds6_16 0 2666 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 1740 2134) (Block.part data6_15 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1740 2134 (by decide +kernel)) (Block.ok.part holds6_15 0 2232 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 1269 2604) (Block.part data6_14 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1269 2604 (by decide +kernel)) (Block.ok.part holds6_14 0 1740 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 1027 2846) (Block.part data6_13 0 1269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1027 2846 (by decide +kernel)) (Block.ok.part holds6_13 0 1269 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 774 3100) (Block.part data6_12 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 774 3100 (by decide +kernel)) (Block.ok.part holds6_12 0 1027 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 380 3493) (Block.part data6_11 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 380 3493 (by decide +kernel)) (Block.ok.part holds6_11 0 774 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 116 3757) (Block.part data6_10 0 380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 116 3757 (by decide +kernel)) (Block.ok.part holds6_10 0 380 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_7 3842 31) (Block.add data6_8 (Block.part data6_9 0 116)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3842 31 (by decide +kernel)) (Block.ok.add holds6_8 (Block.ok.part holds6_9 0 116 (by decide +kernel))))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_6 3763 110) (Block.part data6_7 0 3842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3763 110 (by decide +kernel)) (Block.ok.part holds6_7 0 3842 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_5 3657 217) (Block.part data6_6 0 3763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3657 217 (by decide +kernel)) (Block.ok.part holds6_6 0 3763 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 3692 181) (Block.part data6_5 0 3657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3692 181 (by decide +kernel)) (Block.ok.part holds6_5 0 3657 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 3733 140) (Block.part data6_4 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3733 140 (by decide +kernel)) (Block.ok.part holds6_4 0 3692 (by decide +kernel)))
