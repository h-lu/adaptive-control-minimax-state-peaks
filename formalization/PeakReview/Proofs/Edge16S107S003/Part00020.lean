module

public import PeakReview.Proofs.Edge16S107S003.Part00013

/-! Terminal root 16. The kernel checks every transition on 162,040 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 913 3052) (Block.part data5_3 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 913 3052 (by decide +kernel)) (Block.ok.part holds5_3 0 1348 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 448 3516) (Block.part data5_2 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 448 3516 (by decide +kernel)) (Block.ok.part holds5_2 0 913 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 448 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2837 1030) data4_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2837 1030 (by decide +kernel)) holds4_16)

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1740 2127) (Block.part data4_15 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1740 2127 (by decide +kernel)) (Block.ok.part holds4_15 0 2837 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 800 3067) (Block.part data4_14 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 800 3067 (by decide +kernel)) (Block.ok.part holds4_14 0 1740 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3839 28) (Block.add data4_12 (Block.part data4_13 0 800)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3839 28 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 800 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 3013 854) (Block.part data4_11 0 3839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3013 854 (by decide +kernel)) (Block.ok.part holds4_11 0 3839 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2299 1568) (Block.part data4_10 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2299 1568 (by decide +kernel)) (Block.ok.part holds4_10 0 3013 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1624 2242) (Block.part data4_9 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1624 2242 (by decide +kernel)) (Block.ok.part holds4_9 0 2299 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 920 2947) (Block.part data4_8 0 1624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 920 2947 (by decide +kernel)) (Block.ok.part holds4_8 0 1624 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 374 3493) (Block.part data4_7 0 920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 374 3493 (by decide +kernel)) (Block.ok.part holds4_7 0 920 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3642 224) (Block.add data4_5 (Block.part data4_6 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3642 224 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 374 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2949 918) (Block.part data4_4 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2949 918 (by decide +kernel)) (Block.ok.part holds4_4 0 3642 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2226 1641) (Block.part data4_3 0 2949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2226 1641 (by decide +kernel)) (Block.ok.part holds4_3 0 2949 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1189 2678) (Block.part data4_2 0 2226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1189 2678 (by decide +kernel)) (Block.ok.part holds4_2 0 2226 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1189 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 3565 330) data3_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3565 330 (by decide +kernel)) holds3_13)

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3283 612) (Block.part data3_12 0 3565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3283 612 (by decide +kernel)) (Block.ok.part holds3_12 0 3565 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 2971 925) (Block.part data3_11 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2971 925 (by decide +kernel)) (Block.ok.part holds3_11 0 3283 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 2681 1214) (Block.part data3_10 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2681 1214 (by decide +kernel)) (Block.ok.part holds3_10 0 2971 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 2308 1587) (Block.part data3_9 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2308 1587 (by decide +kernel)) (Block.ok.part holds3_9 0 2681 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2025 1870) (Block.part data3_8 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2025 1870 (by decide +kernel)) (Block.ok.part holds3_8 0 2308 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1774 2122) (Block.part data3_7 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1774 2122 (by decide +kernel)) (Block.ok.part holds3_7 0 2025 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1578 2317) (Block.part data3_6 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1578 2317 (by decide +kernel)) (Block.ok.part holds3_6 0 1774 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1326 2569) (Block.part data3_5 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1326 2569 (by decide +kernel)) (Block.ok.part holds3_5 0 1578 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1200 2696) (Block.part data3_4 0 1326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1200 2696 (by decide +kernel)) (Block.ok.part holds3_4 0 1326 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1035 2860) (Block.part data3_3 0 1200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1035 2860 (by decide +kernel)) (Block.ok.part holds3_3 0 1200 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 648 3247) (Block.part data3_2 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 648 3247 (by decide +kernel)) (Block.ok.part holds3_2 0 1035 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 648 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_11 3875 66) data2_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3875 66 (by decide +kernel)) holds2_12)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 3784 157) (Block.part data2_11 0 3875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3784 157 (by decide +kernel)) (Block.ok.part holds2_11 0 3875 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3810 131) (Block.part data2_10 0 3784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3810 131 (by decide +kernel)) (Block.ok.part holds2_10 0 3784 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3768 173) (Block.part data2_9 0 3810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3768 173 (by decide +kernel)) (Block.ok.part holds2_9 0 3810 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 3730 211) (Block.part data2_8 0 3768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3730 211 (by decide +kernel)) (Block.ok.part holds2_8 0 3768 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3695 246) (Block.part data2_7 0 3730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3695 246 (by decide +kernel)) (Block.ok.part holds2_7 0 3730 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3777 164) (Block.part data2_6 0 3695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3777 164 (by decide +kernel)) (Block.ok.part holds2_6 0 3695 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3826 115) (Block.part data2_5 0 3777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3826 115 (by decide +kernel)) (Block.ok.part holds2_5 0 3777 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3903 38) (Block.part data2_4 0 3826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3903 38 (by decide +kernel)) (Block.ok.part holds2_4 0 3826 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_3 37 3866)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 37 3866 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 48 3893) (Block.part data2_3 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 48 3893 (by decide +kernel)) (Block.ok.part holds2_3 0 37 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 120 3821) (Block.part data2_2 0 48))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 120 3821 (by decide +kernel)) (Block.ok.part holds2_2 0 48 (by decide +kernel)))
