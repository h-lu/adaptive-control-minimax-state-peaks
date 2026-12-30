module

public import PeakReview.Proofs.Edge16S106S007.Part00006

/-! Terminal root 16. The kernel checks every transition on 152,196 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 512 3482) (Block.part data3_8 0 42))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 512 3482 (by decide +kernel)) (Block.ok.part holds3_8 0 42 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 1135 2860) (Block.part data3_7 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1135 2860 (by decide +kernel)) (Block.ok.part holds3_7 0 512 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 1841 2154) (Block.part data3_6 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1841 2154 (by decide +kernel)) (Block.ok.part holds3_6 0 1135 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 2486 1509) (Block.part data3_5 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2486 1509 (by decide +kernel)) (Block.ok.part holds3_5 0 1841 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3174 821) (Block.part data3_4 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3174 821 (by decide +kernel)) (Block.ok.part holds3_4 0 2486 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 3894 101) (Block.part data3_3 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3894 101 (by decide +kernel)) (Block.ok.part holds3_3 0 3174 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 784 3110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 784 3110 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1772 2223) (Block.part data3_2 0 784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1772 2223 (by decide +kernel)) (Block.ok.part holds3_2 0 784 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2865 1129) (Block.part data3_1 0 1772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2865 1129 (by decide +kernel)) (Block.ok.part holds3_1 0 1772 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2865 (by decide +kernel))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.add (Block.part data2_16 3049 841) data2_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_16 3049 841 (by decide +kernel)) holds2_17)

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_15 2274 1616) (Block.part data2_16 0 3049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 2274 1616 (by decide +kernel)) (Block.ok.part holds2_16 0 3049 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 1603 2287) (Block.part data2_15 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 1603 2287 (by decide +kernel)) (Block.ok.part holds2_15 0 2274 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 975 2915) (Block.part data2_14 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 975 2915 (by decide +kernel)) (Block.ok.part holds2_14 0 1603 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 447 3443) (Block.part data2_13 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 447 3443 (by decide +kernel)) (Block.ok.part holds2_13 0 975 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 29 3862) (Block.part data2_12 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 29 3862 (by decide +kernel)) (Block.ok.part holds2_12 0 447 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 3519 371) (Block.add data2_10 (Block.part data2_11 0 29)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3519 371 (by decide +kernel)) (Block.ok.add holds2_10 (Block.ok.part holds2_11 0 29 (by decide +kernel))))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 3022 868) (Block.part data2_9 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3022 868 (by decide +kernel)) (Block.ok.part holds2_9 0 3519 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 2414 1476) (Block.part data2_8 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2414 1476 (by decide +kernel)) (Block.ok.part holds2_8 0 3022 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2000 1890) (Block.part data2_7 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2000 1890 (by decide +kernel)) (Block.ok.part holds2_7 0 2414 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1528 2363) (Block.part data2_6 0 2000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1528 2363 (by decide +kernel)) (Block.ok.part holds2_6 0 2000 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1104 2786) (Block.part data2_5 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1104 2786 (by decide +kernel)) (Block.ok.part holds2_5 0 1528 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 711 3179) (Block.part data2_4 0 1104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 711 3179 (by decide +kernel)) (Block.ok.part holds2_4 0 1104 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 444 3446) (Block.part data2_3 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 444 3446 (by decide +kernel)) (Block.ok.part holds2_3 0 711 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 221 3669) (Block.part data2_2 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 221 3669 (by decide +kernel)) (Block.ok.part holds2_2 0 444 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 221 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_14 2890 1080) data1_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_14 2890 1080 (by decide +kernel)) holds1_15)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_13 1833 2136) (Block.part data1_14 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 1833 2136 (by decide +kernel)) (Block.ok.part holds1_14 0 2890 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 723 3247) (Block.part data1_13 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 723 3247 (by decide +kernel)) (Block.ok.part holds1_13 0 1833 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 3619 351) (Block.add data1_11 (Block.part data1_12 0 723)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3619 351 (by decide +kernel)) (Block.ok.add holds1_11 (Block.ok.part holds1_12 0 723 (by decide +kernel))))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 2669 1300) (Block.part data1_10 0 3619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2669 1300 (by decide +kernel)) (Block.ok.part holds1_10 0 3619 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 1679 2291) (Block.part data1_9 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1679 2291 (by decide +kernel)) (Block.ok.part holds1_9 0 2669 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 680 3290) (Block.part data1_8 0 1679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 680 3290 (by decide +kernel)) (Block.ok.part holds1_8 0 1679 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3801 169) (Block.add data1_6 (Block.part data1_7 0 680)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3801 169 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 680 (by decide +kernel))))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 3043 926) (Block.part data1_5 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3043 926 (by decide +kernel)) (Block.ok.part holds1_5 0 3801 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2246 1724) (Block.part data1_4 0 3043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2246 1724 (by decide +kernel)) (Block.ok.part holds1_4 0 3043 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1457 2512) (Block.part data1_3 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1457 2512 (by decide +kernel)) (Block.ok.part holds1_3 0 2246 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 749 3221) (Block.part data1_2 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 749 3221 (by decide +kernel)) (Block.ok.part holds1_2 0 1457 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 749 (by decide +kernel)))
