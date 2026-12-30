module

public import PeakReview.Proofs.Edge16S107S005.Part00020

/-! Terminal root 16. The kernel checks every transition on 128,087 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3670 336) (Block.add data3_8 (Block.part data3_9 0 379)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3670 336 (by decide +kernel)) (Block.ok.add holds3_8 (Block.ok.part holds3_9 0 379 (by decide +kernel))))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2893 1112) (Block.part data3_7 0 3670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2893 1112 (by decide +kernel)) (Block.ok.part holds3_7 0 3670 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2299 1707) (Block.part data3_6 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2299 1707 (by decide +kernel)) (Block.ok.part holds3_6 0 2893 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1756 2250) (Block.part data3_5 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1756 2250 (by decide +kernel)) (Block.ok.part holds3_5 0 2299 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1310 2695) (Block.part data3_4 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1310 2695 (by decide +kernel)) (Block.ok.part holds3_4 0 1756 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 882 3124) (Block.part data3_3 0 1310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 882 3124 (by decide +kernel)) (Block.ok.part holds3_3 0 1310 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 373 3633) (Block.part data3_2 0 882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 373 3633 (by decide +kernel)) (Block.ok.part holds3_2 0 882 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 373 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 3504 469) data2_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3504 469 (by decide +kernel)) holds2_12)

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 3035 938) (Block.part data2_11 0 3504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3035 938 (by decide +kernel)) (Block.ok.part holds2_11 0 3504 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 2654 1319) (Block.part data2_10 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2654 1319 (by decide +kernel)) (Block.ok.part holds2_10 0 3035 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 2219 1754) (Block.part data2_9 0 2654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2219 1754 (by decide +kernel)) (Block.ok.part holds2_9 0 2654 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 1799 2174) (Block.part data2_8 0 2219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1799 2174 (by decide +kernel)) (Block.ok.part holds2_8 0 2219 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1380 2593) (Block.part data2_7 0 1799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1380 2593 (by decide +kernel)) (Block.ok.part holds2_7 0 1799 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1012 2961) (Block.part data2_6 0 1380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1012 2961 (by decide +kernel)) (Block.ok.part holds2_6 0 1380 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 765 3208) (Block.part data2_5 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 765 3208 (by decide +kernel)) (Block.ok.part holds2_5 0 1012 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 510 3463) (Block.part data2_4 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 510 3463 (by decide +kernel)) (Block.ok.part holds2_4 0 765 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 333 3640) (Block.part data2_3 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 333 3640 (by decide +kernel)) (Block.ok.part holds2_3 0 510 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 114 3859) (Block.part data2_2 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 114 3859 (by decide +kernel)) (Block.ok.part holds2_2 0 333 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 114 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 240 3664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 240 3664 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 579 3325) (Block.part data1_11 0 240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 579 3325 (by decide +kernel)) (Block.ok.part holds1_11 0 240 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 970 2934) (Block.part data1_10 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 970 2934 (by decide +kernel)) (Block.ok.part holds1_10 0 579 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 1333 2570) (Block.part data1_9 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1333 2570 (by decide +kernel)) (Block.ok.part holds1_9 0 970 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 1600 2304) (Block.part data1_8 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1600 2304 (by decide +kernel)) (Block.ok.part holds1_8 0 1333 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1852 2052) (Block.part data1_7 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1852 2052 (by decide +kernel)) (Block.ok.part holds1_7 0 1600 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 2229 1675) (Block.part data1_6 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2229 1675 (by decide +kernel)) (Block.ok.part holds1_6 0 1852 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2639 1264) (Block.part data1_5 0 2229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2639 1264 (by decide +kernel)) (Block.ok.part holds1_5 0 2229 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3076 828) (Block.part data1_4 0 2639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3076 828 (by decide +kernel)) (Block.ok.part holds1_4 0 2639 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3371 533) (Block.part data1_3 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3371 533 (by decide +kernel)) (Block.ok.part holds1_3 0 3076 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3502 402) (Block.part data1_2 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3502 402 (by decide +kernel)) (Block.ok.part holds1_2 0 3371 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3695 208) (Block.part data1_1 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3695 208 (by decide +kernel)) (Block.ok.part holds1_1 0 3502 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3695 (by decide +kernel))
