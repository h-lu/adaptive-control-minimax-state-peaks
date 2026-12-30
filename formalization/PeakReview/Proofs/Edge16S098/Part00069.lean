module

public import PeakReview.Proofs.Edge16S098.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,626 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 3548 452) (Block.add data18_13 (Block.part data18_14 0 40)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3548 452 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 40 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 2995 1005) (Block.part data18_12 0 3548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2995 1005 (by decide +kernel)) (Block.ok.part holds18_12 0 3548 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2459 1541) (Block.part data18_11 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2459 1541 (by decide +kernel)) (Block.ok.part holds18_11 0 2995 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 1944 2056) (Block.part data18_10 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1944 2056 (by decide +kernel)) (Block.ok.part holds18_10 0 2459 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 1761 2239) (Block.part data18_9 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1761 2239 (by decide +kernel)) (Block.ok.part holds18_9 0 1944 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 1403 2597) (Block.part data18_8 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1403 2597 (by decide +kernel)) (Block.ok.part holds18_8 0 1761 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 1008 2992) (Block.part data18_7 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1008 2992 (by decide +kernel)) (Block.ok.part holds18_7 0 1403 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 826 3174) (Block.part data18_6 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 826 3174 (by decide +kernel)) (Block.ok.part holds18_6 0 1008 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 675 3325) (Block.part data18_5 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 675 3325 (by decide +kernel)) (Block.ok.part holds18_5 0 826 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 412 3588) (Block.part data18_4 0 675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 412 3588 (by decide +kernel)) (Block.ok.part holds18_4 0 675 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 199 3801) (Block.part data18_3 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 199 3801 (by decide +kernel)) (Block.ok.part holds18_3 0 412 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 34 3966) (Block.part data18_2 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 34 3966 (by decide +kernel)) (Block.ok.part holds18_2 0 199 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 34 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 2367 1648) data17_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2367 1648 (by decide +kernel)) holds17_27)

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 825 3190) (Block.part data17_26 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 825 3190 (by decide +kernel)) (Block.ok.part holds17_26 0 2367 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 3136 879) (Block.add data17_24 (Block.part data17_25 0 825)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3136 879 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 825 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 1594 2420) (Block.part data17_23 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1594 2420 (by decide +kernel)) (Block.ok.part holds17_23 0 3136 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 93 3922) (Block.part data17_22 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 93 3922 (by decide +kernel)) (Block.ok.part holds17_22 0 1594 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 2787 1228) (Block.add data17_20 (Block.part data17_21 0 93)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2787 1228 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 93 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 1204 2811) (Block.part data17_19 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1204 2811 (by decide +kernel)) (Block.ok.part holds17_19 0 2787 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 3779 235) (Block.add data17_17 (Block.part data17_18 0 1204)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3779 235 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 1204 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 2400 1615) (Block.part data17_16 0 3779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2400 1615 (by decide +kernel)) (Block.ok.part holds17_16 0 3779 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 1161 2854) (Block.part data17_15 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1161 2854 (by decide +kernel)) (Block.ok.part holds17_15 0 2400 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3930 85) (Block.add data17_13 (Block.part data17_14 0 1161)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3930 85 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 1161 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2802 1212) (Block.part data17_12 0 3930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2802 1212 (by decide +kernel)) (Block.ok.part holds17_12 0 3930 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 1828 2187) (Block.part data17_11 0 2802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1828 2187 (by decide +kernel)) (Block.ok.part holds17_11 0 2802 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 924 3091) (Block.part data17_10 0 1828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 924 3091 (by decide +kernel)) (Block.ok.part holds17_10 0 1828 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 119 3896) (Block.part data17_9 0 924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 119 3896 (by decide +kernel)) (Block.ok.part holds17_9 0 924 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3349 666) (Block.add data17_7 (Block.part data17_8 0 119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3349 666 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 119 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2798 1216) (Block.part data17_6 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2798 1216 (by decide +kernel)) (Block.ok.part holds17_6 0 3349 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2101 1914) (Block.part data17_5 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2101 1914 (by decide +kernel)) (Block.ok.part holds17_5 0 2798 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1508 2507) (Block.part data17_4 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1508 2507 (by decide +kernel)) (Block.ok.part holds17_4 0 2101 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 955 3060) (Block.part data17_3 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 955 3060 (by decide +kernel)) (Block.ok.part holds17_3 0 1508 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 399 3616) (Block.part data17_2 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 399 3616 (by decide +kernel)) (Block.ok.part holds17_2 0 955 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 399 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 2026 1912) data16_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2026 1912 (by decide +kernel)) holds16_21)

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 185 3753) (Block.part data16_20 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 185 3753 (by decide +kernel)) (Block.ok.part holds16_20 0 2026 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 2387 1551) (Block.add data16_18 (Block.part data16_19 0 185)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2387 1551 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 185 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 700 3238) (Block.part data16_17 0 2387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 700 3238 (by decide +kernel)) (Block.ok.part holds16_17 0 2387 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 2832 1106) (Block.add data16_15 (Block.part data16_16 0 700)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2832 1106 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 700 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 1125 2813) (Block.part data16_14 0 2832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1125 2813 (by decide +kernel)) (Block.ok.part holds16_14 0 2832 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3544 394) (Block.add data16_12 (Block.part data16_13 0 1125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3544 394 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 1125 (by decide +kernel))))
