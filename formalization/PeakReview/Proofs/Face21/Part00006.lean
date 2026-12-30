module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face21.Data

/-! Terminal root 21. The kernel checks every transition on 155,449 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face21
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 21 := .inr (by decide)

theorem holds45_0 : Block.ok 21 data45_0 :=
  Block.pass (b := Block.empty) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds44_0 : Block.ok 21 data44_0 :=
  Block.pass (b := data45_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds45_0

theorem holds43_0 : Block.ok 21 data43_0 :=
  Block.pass (b := data44_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds44_0

theorem holds42_0 : Block.ok 21 data42_0 :=
  Block.pass (b := data43_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds43_0

theorem holds41_0 : Block.ok 21 data41_0 :=
  Block.pass (b := data42_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds42_0

theorem holds40_0 : Block.ok 21 data40_0 :=
  Block.pass (b := data41_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds41_0

theorem holds39_0 : Block.ok 21 data39_0 :=
  Block.pass (b := data40_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds40_0

theorem holds38_1 : Block.ok 21 data38_1 :=
  Block.pass (b := (Block.part data39_0 1231 894)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 1231 894 (by decide +kernel))

theorem holds38_0 : Block.ok 21 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 1231)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 1231 (by decide +kernel))

theorem holds37_2 : Block.ok 21 data37_2 :=
  Block.pass (b := (Block.part data38_1 1136 1834)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_1 1136 1834 (by decide +kernel))

theorem holds37_1 : Block.ok 21 data37_1 :=
  Block.pass (b := (Block.add (Block.part data38_0 1950 1020) (Block.part data38_1 0 1136))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_0 1950 1020 (by decide +kernel)) (Block.ok.part holds38_1 0 1136 (by decide +kernel)))

theorem holds37_0 : Block.ok 21 data37_0 :=
  Block.pass (b := (Block.part data38_0 0 1950)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 0 1950 (by decide +kernel))

theorem holds36_3 : Block.ok 21 data36_3 :=
  Block.pass (b := (Block.part data37_2 823 2319)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_2 823 2319 (by decide +kernel))

theorem holds36_2 : Block.ok 21 data36_2 :=
  Block.pass (b := (Block.add (Block.part data37_1 1574 1567) (Block.part data37_2 0 823))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_1 1574 1567 (by decide +kernel)) (Block.ok.part holds37_2 0 823 (by decide +kernel)))

theorem holds36_1 : Block.ok 21 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_0 2260 881) (Block.part data37_1 0 1574))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_0 2260 881 (by decide +kernel)) (Block.ok.part holds37_1 0 1574 (by decide +kernel)))

theorem holds36_0 : Block.ok 21 data36_0 :=
  Block.pass (b := (Block.part data37_0 0 2260)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_0 0 2260 (by decide +kernel))

theorem holds35_3 : Block.ok 21 data35_3 :=
  Block.pass (b := (Block.part data36_3 19 2882)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_3 19 2882 (by decide +kernel))

theorem holds35_2 : Block.ok 21 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_1 2772 129) (Block.add data36_2 (Block.part data36_3 0 19)))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_1 2772 129 (by decide +kernel)) (Block.ok.add holds36_2 (Block.ok.part holds36_3 0 19 (by decide +kernel))))

theorem holds35_1 : Block.ok 21 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_0 2725 175) (Block.part data36_1 0 2772))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_0 2725 175 (by decide +kernel)) (Block.ok.part holds36_1 0 2772 (by decide +kernel)))

theorem holds35_0 : Block.ok 21 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 2725)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 2725 (by decide +kernel))

theorem holds34_3 : Block.ok 21 data34_3 :=
  Block.pass (b := (Block.part data35_3 109 3177)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_3 109 3177 (by decide +kernel))

theorem holds34_2 : Block.ok 21 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_2 20 3266) (Block.part data35_3 0 109))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_2 20 3266 (by decide +kernel)) (Block.ok.part holds35_3 0 109 (by decide +kernel)))

theorem holds34_1 : Block.ok 21 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_0 3142 144) (Block.add data35_1 (Block.part data35_2 0 20)))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_0 3142 144 (by decide +kernel)) (Block.ok.add holds35_1 (Block.ok.part holds35_2 0 20 (by decide +kernel))))

theorem holds34_0 : Block.ok 21 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 3142)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 3142 (by decide +kernel))

theorem holds33_4 : Block.ok 21 data33_4 :=
  Block.pass (b := (Block.part data34_3 1063 2473)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_3 1063 2473 (by decide +kernel))

theorem holds33_3 : Block.ok 21 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_2 1819 1716) (Block.part data34_3 0 1063))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 1819 1716 (by decide +kernel)) (Block.ok.part holds34_3 0 1063 (by decide +kernel)))

theorem holds33_2 : Block.ok 21 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_1 2341 1195) (Block.part data34_2 0 1819))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 2341 1195 (by decide +kernel)) (Block.ok.part holds34_2 0 1819 (by decide +kernel)))

theorem holds33_1 : Block.ok 21 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_0 2851 684) (Block.part data34_1 0 2341))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_0 2851 684 (by decide +kernel)) (Block.ok.part holds34_1 0 2341 (by decide +kernel)))

theorem holds33_0 : Block.ok 21 data33_0 :=
  Block.pass (b := (Block.part data34_0 0 2851)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 0 2851 (by decide +kernel))

theorem holds32_4 : Block.ok 21 data32_4 :=
  Block.pass (b := (Block.part data33_4 589 2389)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_4 589 2389 (by decide +kernel))

theorem holds32_3 : Block.ok 21 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_3 721 2256) (Block.part data33_4 0 589))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 721 2256 (by decide +kernel)) (Block.ok.part holds33_4 0 589 (by decide +kernel)))

theorem holds32_2 : Block.ok 21 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_2 408 2569) (Block.part data33_3 0 721))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 408 2569 (by decide +kernel)) (Block.ok.part holds33_3 0 721 (by decide +kernel)))

theorem holds32_1 : Block.ok 21 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_1 75 2902) (Block.part data33_2 0 408))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 75 2902 (by decide +kernel)) (Block.ok.part holds33_2 0 408 (by decide +kernel)))

theorem holds32_0 : Block.ok 21 data32_0 :=
  Block.pass (b := (Block.add data33_0 (Block.part data33_1 0 75))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds33_0 (Block.ok.part holds33_1 0 75 (by decide +kernel)))

theorem holds31_5 : Block.ok 21 data31_5 :=
  Block.pass (b := (Block.part data32_4 1271 1941)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_4 1271 1941 (by decide +kernel))

theorem holds31_4 : Block.ok 21 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_3 2070 1141) (Block.part data32_4 0 1271))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 2070 1141 (by decide +kernel)) (Block.ok.part holds32_4 0 1271 (by decide +kernel)))

theorem holds31_3 : Block.ok 21 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_2 2681 530) (Block.part data32_3 0 2070))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 2681 530 (by decide +kernel)) (Block.ok.part holds32_3 0 2070 (by decide +kernel)))

theorem holds31_2 : Block.ok 21 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 2829 382) (Block.part data32_2 0 2681))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 2829 382 (by decide +kernel)) (Block.ok.part holds32_2 0 2681 (by decide +kernel)))

theorem holds31_1 : Block.ok 21 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 2907 304) (Block.part data32_1 0 2829))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 2907 304 (by decide +kernel)) (Block.ok.part holds32_1 0 2829 (by decide +kernel)))

theorem holds31_0 : Block.ok 21 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 2907)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 2907 (by decide +kernel))

theorem holds30_7 : Block.ok 21 data30_7 :=
  Block.pass (b := (Block.part data31_5 1569 1540)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_5 1569 1540 (by decide +kernel))

theorem holds30_6 : Block.ok 21 data30_6 :=
  Block.pass (b := (Block.add (Block.part data31_4 2834 275) (Block.part data31_5 0 1569))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 2834 275 (by decide +kernel)) (Block.ok.part holds31_5 0 1569 (by decide +kernel)))

theorem holds30_5 : Block.ok 21 data30_5 :=
  Block.pass (b := (Block.part data31_4 691 2143)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_4 691 2143 (by decide +kernel))

theorem holds30_4 : Block.ok 21 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_3 1507 1602) (Block.part data31_4 0 691))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 1507 1602 (by decide +kernel)) (Block.ok.part holds31_4 0 691 (by decide +kernel)))

theorem holds30_3 : Block.ok 21 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 2203 906) (Block.part data31_3 0 1507))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 2203 906 (by decide +kernel)) (Block.ok.part holds31_3 0 1507 (by decide +kernel)))

theorem holds30_2 : Block.ok 21 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 2601 508) (Block.part data31_2 0 2203))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 2601 508 (by decide +kernel)) (Block.ok.part holds31_2 0 2203 (by decide +kernel)))

theorem holds30_1 : Block.ok 21 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2793 315) (Block.part data31_1 0 2601))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2793 315 (by decide +kernel)) (Block.ok.part holds31_1 0 2601 (by decide +kernel)))

theorem holds30_0 : Block.ok 21 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2793)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2793 (by decide +kernel))

theorem holds29_9 : Block.ok 21 data29_9 :=
  Block.pass (b := (Block.part data30_7 990 2237)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_7 990 2237 (by decide +kernel))

theorem holds29_8 : Block.ok 21 data29_8 :=
  Block.pass (b := (Block.add (Block.part data30_6 1665 1562) (Block.part data30_7 0 990))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 1665 1562 (by decide +kernel)) (Block.ok.part holds30_7 0 990 (by decide +kernel)))

theorem holds29_7 : Block.ok 21 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_5 2236 991) (Block.part data30_6 0 1665))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 2236 991 (by decide +kernel)) (Block.ok.part holds30_6 0 1665 (by decide +kernel)))

theorem holds29_6 : Block.ok 21 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_4 2807 420) (Block.part data30_5 0 2236))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 2807 420 (by decide +kernel)) (Block.ok.part holds30_5 0 2236 (by decide +kernel)))

theorem holds29_5 : Block.ok 21 data29_5 :=
  Block.pass (b := (Block.part data30_4 304 2503)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_4 304 2503 (by decide +kernel))

theorem holds29_4 : Block.ok 21 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_3 1085 2142) (Block.part data30_4 0 304))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 1085 2142 (by decide +kernel)) (Block.ok.part holds30_4 0 304 (by decide +kernel)))

theorem holds29_3 : Block.ok 21 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_2 1618 1609) (Block.part data30_3 0 1085))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 1618 1609 (by decide +kernel)) (Block.ok.part holds30_3 0 1085 (by decide +kernel)))
