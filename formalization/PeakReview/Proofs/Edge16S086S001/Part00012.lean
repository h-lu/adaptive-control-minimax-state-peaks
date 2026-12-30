module

public import PeakReview.Proofs.Edge16S086S001.Part00006

/-! Terminal root 16. The kernel checks every transition on 121,499 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 1648 2198) (Block.part data3_8 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1648 2198 (by decide +kernel)) (Block.ok.part holds3_8 0 2140 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1278 2568) (Block.part data3_7 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1278 2568 (by decide +kernel)) (Block.ok.part holds3_7 0 1648 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1006 2840) (Block.part data3_6 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1006 2840 (by decide +kernel)) (Block.ok.part holds3_6 0 1278 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 867 2979) (Block.part data3_5 0 1006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 867 2979 (by decide +kernel)) (Block.ok.part holds3_5 0 1006 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 679 3167) (Block.part data3_4 0 867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 679 3167 (by decide +kernel)) (Block.ok.part holds3_4 0 867 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 329 3517) (Block.part data3_3 0 679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 329 3517 (by decide +kernel)) (Block.ok.part holds3_3 0 679 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 152 3694) (Block.part data3_2 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 152 3694 (by decide +kernel)) (Block.ok.part holds3_2 0 329 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 152 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 3524 483) data2_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3524 483 (by decide +kernel)) holds2_11)

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 2989 1019) (Block.part data2_10 0 3524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2989 1019 (by decide +kernel)) (Block.ok.part holds2_10 0 3524 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 2494 1513) (Block.part data2_9 0 2989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2494 1513 (by decide +kernel)) (Block.ok.part holds2_9 0 2989 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 2085 1923) (Block.part data2_8 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2085 1923 (by decide +kernel)) (Block.ok.part holds2_8 0 2494 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1861 2146) (Block.part data2_7 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1861 2146 (by decide +kernel)) (Block.ok.part holds2_7 0 2085 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1744 2264) (Block.part data2_6 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1744 2264 (by decide +kernel)) (Block.ok.part holds2_6 0 1861 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1658 2349) (Block.part data2_5 0 1744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1658 2349 (by decide +kernel)) (Block.ok.part holds2_5 0 1744 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1314 2694) (Block.part data2_4 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1314 2694 (by decide +kernel)) (Block.ok.part holds2_4 0 1658 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 893 3114) (Block.part data2_3 0 1314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 893 3114 (by decide +kernel)) (Block.ok.part holds2_3 0 1314 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 466 3542) (Block.part data2_2 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 466 3542 (by decide +kernel)) (Block.ok.part holds2_2 0 893 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 466 (by decide +kernel)))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_10 228 3798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 228 3798 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 510 3516) (Block.part data1_10 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 510 3516 (by decide +kernel)) (Block.ok.part holds1_10 0 228 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 720 3306) (Block.part data1_9 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 720 3306 (by decide +kernel)) (Block.ok.part holds1_9 0 510 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 845 3181) (Block.part data1_8 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 845 3181 (by decide +kernel)) (Block.ok.part holds1_8 0 720 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1232 2794) (Block.part data1_7 0 845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1232 2794 (by decide +kernel)) (Block.ok.part holds1_7 0 845 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1661 2364) (Block.part data1_6 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1661 2364 (by decide +kernel)) (Block.ok.part holds1_6 0 1232 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2173 1853) (Block.part data1_5 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2173 1853 (by decide +kernel)) (Block.ok.part holds1_5 0 1661 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2566 1460) (Block.part data1_4 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2566 1460 (by decide +kernel)) (Block.ok.part holds1_4 0 2173 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2953 1073) (Block.part data1_3 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2953 1073 (by decide +kernel)) (Block.ok.part holds1_3 0 2566 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3321 705) (Block.part data1_2 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3321 705 (by decide +kernel)) (Block.ok.part holds1_2 0 2953 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3699 326) (Block.part data1_1 0 3321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3699 326 (by decide +kernel)) (Block.ok.part holds1_1 0 3321 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3699 (by decide +kernel))
