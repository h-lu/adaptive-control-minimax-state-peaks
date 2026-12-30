module

public import PeakReview.Proofs.Edge16S089S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 127,874 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 1920 1998) (Block.part data3_10 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1920 1998 (by decide +kernel)) (Block.ok.part holds3_10 0 2466 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 1515 2403) (Block.part data3_9 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1515 2403 (by decide +kernel)) (Block.ok.part holds3_9 0 1920 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 1250 2668) (Block.part data3_8 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1250 2668 (by decide +kernel)) (Block.ok.part holds3_8 0 1515 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1013 2905) (Block.part data3_7 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1013 2905 (by decide +kernel)) (Block.ok.part holds3_7 0 1250 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 861 3057) (Block.part data3_6 0 1013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 861 3057 (by decide +kernel)) (Block.ok.part holds3_6 0 1013 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 641 3277) (Block.part data3_5 0 861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 641 3277 (by decide +kernel)) (Block.ok.part holds3_5 0 861 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 406 3512) (Block.part data3_4 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 406 3512 (by decide +kernel)) (Block.ok.part holds3_4 0 641 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 196 3722) (Block.part data3_3 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 196 3722 (by decide +kernel)) (Block.ok.part holds3_3 0 406 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 223 3695) (Block.part data3_2 0 196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 223 3695 (by decide +kernel)) (Block.ok.part holds3_2 0 196 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 223 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 3195 797) data2_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3195 797 (by decide +kernel)) holds2_13)

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 2578 1415) (Block.part data2_12 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2578 1415 (by decide +kernel)) (Block.ok.part holds2_12 0 3195 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 1777 2215) (Block.part data2_11 0 2578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1777 2215 (by decide +kernel)) (Block.ok.part holds2_11 0 2578 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 1027 2966) (Block.part data2_10 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1027 2966 (by decide +kernel)) (Block.ok.part holds2_10 0 1777 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_8 381 3611) (Block.part data2_9 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 381 3611 (by decide +kernel)) (Block.ok.part holds2_9 0 1027 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 3671 321) (Block.add data2_7 (Block.part data2_8 0 381)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3671 321 (by decide +kernel)) (Block.ok.add holds2_7 (Block.ok.part holds2_8 0 381 (by decide +kernel))))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 3011 982) (Block.part data2_6 0 3671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3011 982 (by decide +kernel)) (Block.ok.part holds2_6 0 3671 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 2326 1666) (Block.part data2_5 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2326 1666 (by decide +kernel)) (Block.ok.part holds2_5 0 3011 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1697 2296) (Block.part data2_4 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1697 2296 (by decide +kernel)) (Block.ok.part holds2_4 0 2326 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1023 2969) (Block.part data2_3 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1023 2969 (by decide +kernel)) (Block.ok.part holds2_3 0 1697 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 528 3465) (Block.part data2_2 0 1023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 528 3465 (by decide +kernel)) (Block.ok.part holds2_2 0 1023 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 528 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 3354 449) data1_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3354 449 (by decide +kernel)) holds1_11)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2896 906) (Block.part data1_10 0 3354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2896 906 (by decide +kernel)) (Block.ok.part holds1_10 0 3354 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2616 1187) (Block.part data1_9 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2616 1187 (by decide +kernel)) (Block.ok.part holds1_9 0 2896 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 2114 1688) (Block.part data1_8 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2114 1688 (by decide +kernel)) (Block.ok.part holds1_8 0 2616 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1781 2022) (Block.part data1_7 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1781 2022 (by decide +kernel)) (Block.ok.part holds1_7 0 2114 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1528 2275) (Block.part data1_6 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1528 2275 (by decide +kernel)) (Block.ok.part holds1_6 0 1781 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1164 2638) (Block.part data1_5 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1164 2638 (by decide +kernel)) (Block.ok.part holds1_5 0 1528 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 825 2978) (Block.part data1_4 0 1164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 825 2978 (by decide +kernel)) (Block.ok.part holds1_4 0 1164 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 590 3212) (Block.part data1_3 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 590 3212 (by decide +kernel)) (Block.ok.part holds1_3 0 825 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 298 3505) (Block.part data1_2 0 590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 298 3505 (by decide +kernel)) (Block.ok.part holds1_2 0 590 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 298 (by decide +kernel)))
