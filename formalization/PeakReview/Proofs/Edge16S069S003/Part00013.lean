module

public import PeakReview.Proofs.Edge16S069S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,398 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2350 1421) (Block.part data4_2 0 1772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2350 1421 (by decide +kernel)) (Block.ok.part holds4_2 0 1772 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3035 735) (Block.part data4_1 0 2350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3035 735 (by decide +kernel)) (Block.ok.part holds4_1 0 2350 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3035 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_14 3122 697) data3_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3122 697 (by decide +kernel)) holds3_15)

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_13 2489 1331) (Block.part data3_14 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 2489 1331 (by decide +kernel)) (Block.ok.part holds3_14 0 3122 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 1918 1901) (Block.part data3_13 0 2489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1918 1901 (by decide +kernel)) (Block.ok.part holds3_13 0 2489 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 1323 2496) (Block.part data3_12 0 1918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1323 2496 (by decide +kernel)) (Block.ok.part holds3_12 0 1918 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 1037 2783) (Block.part data3_11 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 1037 2783 (by decide +kernel)) (Block.ok.part holds3_11 0 1323 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 608 3211) (Block.part data3_10 0 1037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 608 3211 (by decide +kernel)) (Block.ok.part holds3_10 0 1037 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 313 3506) (Block.part data3_9 0 608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 313 3506 (by decide +kernel)) (Block.ok.part holds3_9 0 608 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 70 3750) (Block.part data3_8 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 70 3750 (by decide +kernel)) (Block.ok.part holds3_8 0 313 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3713 107) (Block.add data3_6 (Block.part data3_7 0 70)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3713 107 (by decide +kernel)) (Block.ok.add holds3_6 (Block.ok.part holds3_7 0 70 (by decide +kernel))))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3712 107) (Block.part data3_5 0 3713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3712 107 (by decide +kernel)) (Block.ok.part holds3_5 0 3713 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3595 224) (Block.part data3_4 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3595 224 (by decide +kernel)) (Block.ok.part holds3_4 0 3712 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3629 191) (Block.part data3_3 0 3595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3629 191 (by decide +kernel)) (Block.ok.part holds3_3 0 3595 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3602 217) (Block.part data3_2 0 3629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3602 217 (by decide +kernel)) (Block.ok.part holds3_2 0 3629 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3623 196) (Block.part data3_1 0 3602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3623 196 (by decide +kernel)) (Block.ok.part holds3_1 0 3602 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3623)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3623 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 3053 909) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3053 909 (by decide +kernel)) holds2_14)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 2173 1789) (Block.part data2_13 0 3053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2173 1789 (by decide +kernel)) (Block.ok.part holds2_13 0 3053 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1431 2532) (Block.part data2_12 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1431 2532 (by decide +kernel)) (Block.ok.part holds2_12 0 2173 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 815 3147) (Block.part data2_11 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 815 3147 (by decide +kernel)) (Block.ok.part holds2_11 0 1431 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 256 3706) (Block.part data2_10 0 815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 256 3706 (by decide +kernel)) (Block.ok.part holds2_10 0 815 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3637 325) (Block.add data2_8 (Block.part data2_9 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3637 325 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 256 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2984 978) (Block.part data2_7 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2984 978 (by decide +kernel)) (Block.ok.part holds2_7 0 3637 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2459 1504) (Block.part data2_6 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2459 1504 (by decide +kernel)) (Block.ok.part holds2_6 0 2984 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1913 2049) (Block.part data2_5 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1913 2049 (by decide +kernel)) (Block.ok.part holds2_5 0 2459 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1253 2709) (Block.part data2_4 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1253 2709 (by decide +kernel)) (Block.ok.part holds2_4 0 1913 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 719 3244) (Block.part data2_3 0 1253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 719 3244 (by decide +kernel)) (Block.ok.part holds2_3 0 1253 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 311 3651) (Block.part data2_2 0 719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 311 3651 (by decide +kernel)) (Block.ok.part holds2_2 0 719 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 311 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 3075 809) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3075 809 (by decide +kernel)) holds1_12)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2200 1684) (Block.part data1_11 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2200 1684 (by decide +kernel)) (Block.ok.part holds1_11 0 3075 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 1552 2331) (Block.part data1_10 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1552 2331 (by decide +kernel)) (Block.ok.part holds1_10 0 2200 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 881 3003) (Block.part data1_9 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 881 3003 (by decide +kernel)) (Block.ok.part holds1_9 0 1552 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 112 3772) (Block.part data1_8 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 112 3772 (by decide +kernel)) (Block.ok.part holds1_8 0 881 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3248 636) (Block.add data1_6 (Block.part data1_7 0 112)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3248 636 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 112 (by decide +kernel))))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 2700 1184) (Block.part data1_5 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2700 1184 (by decide +kernel)) (Block.ok.part holds1_5 0 3248 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 1993 1890) (Block.part data1_4 0 2700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1993 1890 (by decide +kernel)) (Block.ok.part holds1_4 0 2700 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1223 2661) (Block.part data1_3 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1223 2661 (by decide +kernel)) (Block.ok.part holds1_3 0 1993 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 553 3331) (Block.part data1_2 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 553 3331 (by decide +kernel)) (Block.ok.part holds1_2 0 1223 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 553 (by decide +kernel)))
