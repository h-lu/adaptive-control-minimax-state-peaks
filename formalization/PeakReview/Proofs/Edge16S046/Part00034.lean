module

public import PeakReview.Proofs.Edge16S046.Part00027

/-! Terminal root 16. The kernel checks every transition on 163,100 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S046
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_21 2317 1643) (Block.part data17_22 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2317 1643 (by decide +kernel)) (Block.ok.part holds17_22 0 3187 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 1322 2638) (Block.part data17_21 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1322 2638 (by decide +kernel)) (Block.ok.part holds17_21 0 2317 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 386 3574) (Block.part data17_20 0 1322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 386 3574 (by decide +kernel)) (Block.ok.part holds17_20 0 1322 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_17 3404 556) (Block.add data17_18 (Block.part data17_19 0 386)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3404 556 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 386 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 2453 1507) (Block.part data17_17 0 3404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2453 1507 (by decide +kernel)) (Block.ok.part holds17_17 0 3404 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 1400 2560) (Block.part data17_16 0 2453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1400 2560 (by decide +kernel)) (Block.ok.part holds17_16 0 2453 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 463 3497) (Block.part data17_15 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 463 3497 (by decide +kernel)) (Block.ok.part holds17_15 0 1400 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3516 444) (Block.add data17_13 (Block.part data17_14 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3516 444 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 463 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2625 1335) (Block.part data17_12 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2625 1335 (by decide +kernel)) (Block.ok.part holds17_12 0 3516 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 1880 2080) (Block.part data17_11 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1880 2080 (by decide +kernel)) (Block.ok.part holds17_11 0 2625 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 1084 2876) (Block.part data17_10 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1084 2876 (by decide +kernel)) (Block.ok.part holds17_10 0 1880 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 416 3544) (Block.part data17_9 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 416 3544 (by decide +kernel)) (Block.ok.part holds17_9 0 1084 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3732 228) (Block.add data17_7 (Block.part data17_8 0 416)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3732 228 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 416 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2978 982) (Block.part data17_6 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2978 982 (by decide +kernel)) (Block.ok.part holds17_6 0 3732 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2390 1570) (Block.part data17_5 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2390 1570 (by decide +kernel)) (Block.ok.part holds17_5 0 2978 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1885 2075) (Block.part data17_4 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1885 2075 (by decide +kernel)) (Block.ok.part holds17_4 0 2390 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1304 2656) (Block.part data17_3 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1304 2656 (by decide +kernel)) (Block.ok.part holds17_3 0 1885 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 774 3186) (Block.part data17_2 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 774 3186 (by decide +kernel)) (Block.ok.part holds17_2 0 1304 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 774 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2584 1272) data16_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2584 1272 (by decide +kernel)) holds16_19)

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 1203 2653) (Block.part data16_18 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1203 2653 (by decide +kernel)) (Block.ok.part holds16_18 0 2584 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 3691 165) (Block.add data16_16 (Block.part data16_17 0 1203)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3691 165 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 1203 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 2231 1625) (Block.part data16_15 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2231 1625 (by decide +kernel)) (Block.ok.part holds16_15 0 3691 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 872 2984) (Block.part data16_14 0 2231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 872 2984 (by decide +kernel)) (Block.ok.part holds16_14 0 2231 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3354 502) (Block.add data16_12 (Block.part data16_13 0 872)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3354 502 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 872 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 2028 1828) (Block.part data16_11 0 3354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2028 1828 (by decide +kernel)) (Block.ok.part holds16_11 0 3354 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 804 3052) (Block.part data16_10 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 804 3052 (by decide +kernel)) (Block.ok.part holds16_10 0 2028 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3410 446) (Block.add data16_8 (Block.part data16_9 0 804)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3410 446 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 804 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2144 1712) (Block.part data16_7 0 3410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2144 1712 (by decide +kernel)) (Block.ok.part holds16_7 0 3410 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 768 3088) (Block.part data16_6 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 768 3088 (by decide +kernel)) (Block.ok.part holds16_6 0 2144 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3338 518) (Block.add data16_4 (Block.part data16_5 0 768)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3338 518 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 768 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2180 1676) (Block.part data16_3 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2180 1676 (by decide +kernel)) (Block.ok.part holds16_3 0 3338 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1087 2769) (Block.part data16_2 0 2180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1087 2769 (by decide +kernel)) (Block.ok.part holds16_2 0 2180 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1087 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 2883 1084) data15_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2883 1084 (by decide +kernel)) holds15_14)

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 1777 2190) (Block.part data15_13 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1777 2190 (by decide +kernel)) (Block.ok.part holds15_13 0 2883 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 648 3319) (Block.part data15_12 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 648 3319 (by decide +kernel)) (Block.ok.part holds15_12 0 1777 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3589 378) (Block.add data15_10 (Block.part data15_11 0 648)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3589 378 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 648 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2642 1325) (Block.part data15_9 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2642 1325 (by decide +kernel)) (Block.ok.part holds15_9 0 3589 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 1816 2151) (Block.part data15_8 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1816 2151 (by decide +kernel)) (Block.ok.part holds15_8 0 2642 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1000 2967) (Block.part data15_7 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1000 2967 (by decide +kernel)) (Block.ok.part holds15_7 0 1816 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 178 3789) (Block.part data15_6 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 178 3789 (by decide +kernel)) (Block.ok.part holds15_6 0 1000 (by decide +kernel)))
