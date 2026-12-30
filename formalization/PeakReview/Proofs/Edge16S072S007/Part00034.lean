module

public import PeakReview.Proofs.Edge16S072S007.Part00027

/-! Terminal root 16. The kernel checks every transition on 147,886 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_13 737 3105) (Block.part data3_14 0 1410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 737 3105 (by decide +kernel)) (Block.ok.part holds3_14 0 1410 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 3661 181) (Block.add data3_12 (Block.part data3_13 0 737)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3661 181 (by decide +kernel)) (Block.ok.add holds3_12 (Block.ok.part holds3_13 0 737 (by decide +kernel))))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 2905 937) (Block.part data3_11 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2905 937 (by decide +kernel)) (Block.ok.part holds3_11 0 3661 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 2042 1799) (Block.part data3_10 0 2905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2042 1799 (by decide +kernel)) (Block.ok.part holds3_10 0 2905 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 1408 2434) (Block.part data3_9 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1408 2434 (by decide +kernel)) (Block.ok.part holds3_9 0 2042 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 865 2977) (Block.part data3_8 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 865 2977 (by decide +kernel)) (Block.ok.part holds3_8 0 1408 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_6 394 3448) (Block.part data3_7 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 394 3448 (by decide +kernel)) (Block.ok.part holds3_7 0 865 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 3544 298) (Block.add data3_5 (Block.part data3_6 0 394)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3544 298 (by decide +kernel)) (Block.ok.add holds3_5 (Block.ok.part holds3_6 0 394 (by decide +kernel))))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 2731 1111) (Block.part data3_4 0 3544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2731 1111 (by decide +kernel)) (Block.ok.part holds3_4 0 3544 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1899 1943) (Block.part data3_3 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1899 1943 (by decide +kernel)) (Block.ok.part holds3_3 0 2731 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 938 2904) (Block.part data3_2 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 938 2904 (by decide +kernel)) (Block.ok.part holds3_2 0 1899 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 938 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 3520 444) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3520 444 (by decide +kernel)) holds2_14)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 3020 944) (Block.part data2_13 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3020 944 (by decide +kernel)) (Block.ok.part holds2_13 0 3520 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 2293 1671) (Block.part data2_12 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2293 1671 (by decide +kernel)) (Block.ok.part holds2_12 0 3020 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 1677 2287) (Block.part data2_11 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1677 2287 (by decide +kernel)) (Block.ok.part holds2_11 0 2293 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 1023 2941) (Block.part data2_10 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1023 2941 (by decide +kernel)) (Block.ok.part holds2_10 0 1677 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_8 487 3477) (Block.part data2_9 0 1023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 487 3477 (by decide +kernel)) (Block.ok.part holds2_9 0 1023 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 3835 129) (Block.add data2_7 (Block.part data2_8 0 487)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3835 129 (by decide +kernel)) (Block.ok.add holds2_7 (Block.ok.part holds2_8 0 487 (by decide +kernel))))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 3277 687) (Block.part data2_6 0 3835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3277 687 (by decide +kernel)) (Block.ok.part holds2_6 0 3835 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 2664 1300) (Block.part data2_5 0 3277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2664 1300 (by decide +kernel)) (Block.ok.part holds2_5 0 3277 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 2113 1851) (Block.part data2_4 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2113 1851 (by decide +kernel)) (Block.ok.part holds2_4 0 2664 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1428 2536) (Block.part data2_3 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1428 2536 (by decide +kernel)) (Block.ok.part holds2_3 0 2113 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 728 3236) (Block.part data2_2 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 728 3236 (by decide +kernel)) (Block.ok.part holds2_2 0 1428 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 728 (by decide +kernel)))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3376 625) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3376 625 (by decide +kernel)) holds1_12)

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 2860 1141) (Block.part data1_11 0 3376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2860 1141 (by decide +kernel)) (Block.ok.part holds1_11 0 3376 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2429 1573) (Block.part data1_10 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2429 1573 (by decide +kernel)) (Block.ok.part holds1_10 0 2860 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 1925 2076) (Block.part data1_9 0 2429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1925 2076 (by decide +kernel)) (Block.ok.part holds1_9 0 2429 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 1405 2596) (Block.part data1_8 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1405 2596 (by decide +kernel)) (Block.ok.part holds1_8 0 1925 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1134 2868) (Block.part data1_7 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1134 2868 (by decide +kernel)) (Block.ok.part holds1_7 0 1405 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1021 2980) (Block.part data1_6 0 1134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1021 2980 (by decide +kernel)) (Block.ok.part holds1_6 0 1134 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1059 2942) (Block.part data1_5 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1059 2942 (by decide +kernel)) (Block.ok.part holds1_5 0 1021 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 861 3141) (Block.part data1_4 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 861 3141 (by decide +kernel)) (Block.ok.part holds1_4 0 1059 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 580 3421) (Block.part data1_3 0 861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 580 3421 (by decide +kernel)) (Block.ok.part holds1_3 0 861 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 247 3754) (Block.part data1_2 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 247 3754 (by decide +kernel)) (Block.ok.part holds1_2 0 580 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 247 (by decide +kernel)))
