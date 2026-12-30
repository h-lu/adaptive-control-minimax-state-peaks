module

public import PeakReview.Proofs.Edge16S069S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,901 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 1167 2765) (Block.part data5_4 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1167 2765 (by decide +kernel)) (Block.ok.part holds5_4 0 125 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 2360 1571) (Block.part data5_3 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2360 1571 (by decide +kernel)) (Block.ok.part holds5_3 0 1167 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3690 242) (Block.part data5_2 0 2360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3690 242 (by decide +kernel)) (Block.ok.part holds5_2 0 2360 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 1164 2526)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1164 2526 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2535 1396) (Block.part data5_1 0 1164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2535 1396 (by decide +kernel)) (Block.ok.part holds5_1 0 1164 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2535)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2535 (by decide +kernel))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_18 3200 795) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 3200 795 (by decide +kernel)) holds4_19)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_17 2693 1302) (Block.part data4_18 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2693 1302 (by decide +kernel)) (Block.ok.part holds4_18 0 3200 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_16 2343 1652) (Block.part data4_17 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 2343 1652 (by decide +kernel)) (Block.ok.part holds4_17 0 2693 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_15 2111 1884) (Block.part data4_16 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2111 1884 (by decide +kernel)) (Block.ok.part holds4_16 0 2343 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_14 2117 1878) (Block.part data4_15 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2117 1878 (by decide +kernel)) (Block.ok.part holds4_15 0 2111 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_13 2154 1841) (Block.part data4_14 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 2154 1841 (by decide +kernel)) (Block.ok.part holds4_14 0 2117 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_12 2347 1648) (Block.part data4_13 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2347 1648 (by decide +kernel)) (Block.ok.part holds4_13 0 2154 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_11 2658 1337) (Block.part data4_12 0 2347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2658 1337 (by decide +kernel)) (Block.ok.part holds4_12 0 2347 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_10 2841 1154) (Block.part data4_11 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2841 1154 (by decide +kernel)) (Block.ok.part holds4_11 0 2658 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 2917 1078) (Block.part data4_10 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2917 1078 (by decide +kernel)) (Block.ok.part holds4_10 0 2841 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 2916 1079) (Block.part data4_9 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2916 1079 (by decide +kernel)) (Block.ok.part holds4_9 0 2917 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 2909 1086) (Block.part data4_8 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2909 1086 (by decide +kernel)) (Block.ok.part holds4_8 0 2916 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 2908 1087) (Block.part data4_7 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2908 1087 (by decide +kernel)) (Block.ok.part holds4_7 0 2909 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 2989 1006) (Block.part data4_6 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2989 1006 (by decide +kernel)) (Block.ok.part holds4_6 0 2908 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 2982 1013) (Block.part data4_5 0 2989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2982 1013 (by decide +kernel)) (Block.ok.part holds4_5 0 2989 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 3144 851) (Block.part data4_4 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3144 851 (by decide +kernel)) (Block.ok.part holds4_4 0 2982 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3340 655) (Block.part data4_3 0 3144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3340 655 (by decide +kernel)) (Block.ok.part holds4_3 0 3144 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3595 400) (Block.part data4_2 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3595 400 (by decide +kernel)) (Block.ok.part holds4_2 0 3340 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3772 223) (Block.part data4_1 0 3595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3772 223 (by decide +kernel)) (Block.ok.part holds4_1 0 3595 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3772)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3772 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_18 2900 1098) data3_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_18 2900 1098 (by decide +kernel)) holds3_19)

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_17 1873 2125) (Block.part data3_18 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 1873 2125 (by decide +kernel)) (Block.ok.part holds3_18 0 2900 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_16 888 3110) (Block.part data3_17 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 888 3110 (by decide +kernel)) (Block.ok.part holds3_17 0 1873 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 147 3851) (Block.part data3_16 0 888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 147 3851 (by decide +kernel)) (Block.ok.part holds3_16 0 888 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 3442 557) (Block.add data3_14 (Block.part data3_15 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 3442 557 (by decide +kernel)) (Block.ok.add holds3_14 (Block.ok.part holds3_15 0 147 (by decide +kernel))))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 2855 1143) (Block.part data3_13 0 3442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 2855 1143 (by decide +kernel)) (Block.ok.part holds3_13 0 3442 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 2302 1696) (Block.part data3_12 0 2855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2302 1696 (by decide +kernel)) (Block.ok.part holds3_12 0 2855 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 1715 2283) (Block.part data3_11 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 1715 2283 (by decide +kernel)) (Block.ok.part holds3_11 0 2302 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 1173 2825) (Block.part data3_10 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1173 2825 (by decide +kernel)) (Block.ok.part holds3_10 0 1715 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 403 3595) (Block.part data3_9 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 403 3595 (by decide +kernel)) (Block.ok.part holds3_9 0 1173 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 3628 371) (Block.add data3_7 (Block.part data3_8 0 403)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3628 371 (by decide +kernel)) (Block.ok.add holds3_7 (Block.ok.part holds3_8 0 403 (by decide +kernel))))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2891 1107) (Block.part data3_6 0 3628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2891 1107 (by decide +kernel)) (Block.ok.part holds3_6 0 3628 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 2027 1971) (Block.part data3_5 0 2891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2027 1971 (by decide +kernel)) (Block.ok.part holds3_5 0 2891 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1293 2705) (Block.part data3_4 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1293 2705 (by decide +kernel)) (Block.ok.part holds3_4 0 2027 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 702 3296) (Block.part data3_3 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 702 3296 (by decide +kernel)) (Block.ok.part holds3_3 0 1293 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 305 3693) (Block.part data3_2 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 305 3693 (by decide +kernel)) (Block.ok.part holds3_2 0 702 (by decide +kernel)))
