module

public import PeakReview.Proofs.Edge16S107S007.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,236 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 3934 38) (Block.add data6_9 (Block.part data6_10 0 419)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3934 38 (by decide +kernel)) (Block.ok.add holds6_9 (Block.ok.part holds6_10 0 419 (by decide +kernel))))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 3382 591) (Block.part data6_8 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3382 591 (by decide +kernel)) (Block.ok.part holds6_8 0 3934 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 2783 1189) (Block.part data6_7 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2783 1189 (by decide +kernel)) (Block.ok.part holds6_7 0 3382 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2238 1735) (Block.part data6_6 0 2783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2238 1735 (by decide +kernel)) (Block.ok.part holds6_6 0 2783 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 1711 2261) (Block.part data6_5 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1711 2261 (by decide +kernel)) (Block.ok.part holds6_5 0 2238 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1294 2679) (Block.part data6_4 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1294 2679 (by decide +kernel)) (Block.ok.part holds6_4 0 1711 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 743 3229) (Block.part data6_3 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 743 3229 (by decide +kernel)) (Block.ok.part holds6_3 0 1294 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 336 3637) (Block.part data6_2 0 743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 336 3637 (by decide +kernel)) (Block.ok.part holds6_2 0 743 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 336 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_25 2819 1120) data5_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 2819 1120 (by decide +kernel)) holds5_26)

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_24 1761 2179) (Block.part data5_25 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 1761 2179 (by decide +kernel)) (Block.ok.part holds5_25 0 2819 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_23 703 3236) (Block.part data5_24 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 703 3236 (by decide +kernel)) (Block.ok.part holds5_24 0 1761 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 3546 393) (Block.add data5_22 (Block.part data5_23 0 703)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3546 393 (by decide +kernel)) (Block.ok.add holds5_22 (Block.ok.part holds5_23 0 703 (by decide +kernel))))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 2436 1504) (Block.part data5_21 0 3546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2436 1504 (by decide +kernel)) (Block.ok.part holds5_21 0 3546 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_19 1385 2554) (Block.part data5_20 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1385 2554 (by decide +kernel)) (Block.ok.part holds5_20 0 2436 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_18 169 3770) (Block.part data5_19 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 169 3770 (by decide +kernel)) (Block.ok.part holds5_19 0 1385 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 2904 1035) (Block.add data5_17 (Block.part data5_18 0 169)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2904 1035 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 169 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 1553 2387) (Block.part data5_16 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1553 2387 (by decide +kernel)) (Block.ok.part holds5_16 0 2904 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 402 3537) (Block.part data5_15 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 402 3537 (by decide +kernel)) (Block.ok.part holds5_15 0 1553 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 3042 897) (Block.add data5_13 (Block.part data5_14 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3042 897 (by decide +kernel)) (Block.ok.add holds5_13 (Block.ok.part holds5_14 0 402 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 1857 2083) (Block.part data5_12 0 3042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1857 2083 (by decide +kernel)) (Block.ok.part holds5_12 0 3042 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 831 3108) (Block.part data5_11 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 831 3108 (by decide +kernel)) (Block.ok.part holds5_11 0 1857 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 3724 216) (Block.add data5_9 (Block.part data5_10 0 831)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3724 216 (by decide +kernel)) (Block.ok.add holds5_9 (Block.ok.part holds5_10 0 831 (by decide +kernel))))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 2644 1295) (Block.part data5_8 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2644 1295 (by decide +kernel)) (Block.ok.part holds5_8 0 3724 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1691 2249) (Block.part data5_7 0 2644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1691 2249 (by decide +kernel)) (Block.ok.part holds5_7 0 2644 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 572 3367) (Block.part data5_6 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 572 3367 (by decide +kernel)) (Block.ok.part holds5_6 0 1691 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3310 629) (Block.add data5_4 (Block.part data5_5 0 572)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3310 629 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 572 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2150 1790) (Block.part data5_3 0 3310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2150 1790 (by decide +kernel)) (Block.ok.part holds5_3 0 3310 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1052 2887) (Block.part data5_2 0 2150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1052 2887 (by decide +kernel)) (Block.ok.part holds5_2 0 2150 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1052 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_19 3299 698) data4_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 3299 698 (by decide +kernel)) holds4_20)

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 2893 1104) (Block.part data4_19 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 2893 1104 (by decide +kernel)) (Block.ok.part holds4_19 0 3299 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2457 1541) (Block.part data4_18 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2457 1541 (by decide +kernel)) (Block.ok.part holds4_18 0 2893 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 1777 2220) (Block.part data4_17 0 2457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1777 2220 (by decide +kernel)) (Block.ok.part holds4_17 0 2457 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 1075 2922) (Block.part data4_16 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1075 2922 (by decide +kernel)) (Block.ok.part holds4_16 0 1777 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 289 3708) (Block.part data4_15 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 289 3708 (by decide +kernel)) (Block.ok.part holds4_15 0 1075 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 3732 265) (Block.add data4_13 (Block.part data4_14 0 289)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 3732 265 (by decide +kernel)) (Block.ok.add holds4_13 (Block.ok.part holds4_14 0 289 (by decide +kernel))))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3019 978) (Block.part data4_12 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3019 978 (by decide +kernel)) (Block.ok.part holds4_12 0 3732 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 2324 1674) (Block.part data4_11 0 3019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2324 1674 (by decide +kernel)) (Block.ok.part holds4_11 0 3019 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 1528 2469) (Block.part data4_10 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1528 2469 (by decide +kernel)) (Block.ok.part holds4_10 0 2324 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 679 3318) (Block.part data4_9 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 679 3318 (by decide +kernel)) (Block.ok.part holds4_9 0 1528 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 3925 73) (Block.add data4_7 (Block.part data4_8 0 679)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3925 73 (by decide +kernel)) (Block.ok.add holds4_7 (Block.ok.part holds4_8 0 679 (by decide +kernel))))
