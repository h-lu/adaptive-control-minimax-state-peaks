module

public import PeakReview.Proofs.Edge16S093.Part00076

/-! Terminal root 16. The kernel checks every transition on 159,298 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 2562 1386) (Block.part data15_11 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2562 1386 (by decide +kernel)) (Block.ok.part holds15_11 0 3678 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1197 2752) (Block.part data15_10 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1197 2752 (by decide +kernel)) (Block.ok.part holds15_10 0 2562 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3779 169) (Block.add data15_8 (Block.part data15_9 0 1197)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3779 169 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 1197 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2404 1545) (Block.part data15_7 0 3779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2404 1545 (by decide +kernel)) (Block.ok.part holds15_7 0 3779 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 986 2963) (Block.part data15_6 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 986 2963 (by decide +kernel)) (Block.ok.part holds15_6 0 2404 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3655 293) (Block.add data15_4 (Block.part data15_5 0 986)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3655 293 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 986 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2301 1648) (Block.part data15_3 0 3655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2301 1648 (by decide +kernel)) (Block.ok.part holds15_3 0 3655 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1091 2858) (Block.part data15_2 0 2301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1091 2858 (by decide +kernel)) (Block.ok.part holds15_2 0 2301 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1091 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_12 3736 111) data14_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3736 111 (by decide +kernel)) holds14_13)

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 3651 196) (Block.part data14_12 0 3736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 3651 196 (by decide +kernel)) (Block.ok.part holds14_12 0 3736 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3265 582) (Block.part data14_11 0 3651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3265 582 (by decide +kernel)) (Block.ok.part holds14_11 0 3651 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2635 1212) (Block.part data14_10 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2635 1212 (by decide +kernel)) (Block.ok.part holds14_10 0 3265 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1792 2055) (Block.part data14_9 0 2635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1792 2055 (by decide +kernel)) (Block.ok.part holds14_9 0 2635 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 979 2868) (Block.part data14_8 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 979 2868 (by decide +kernel)) (Block.ok.part holds14_8 0 1792 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 98 3749) (Block.part data14_7 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 98 3749 (by decide +kernel)) (Block.ok.part holds14_7 0 979 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2958 889) (Block.add data14_5 (Block.part data14_6 0 98)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2958 889 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 98 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2111 1736) (Block.part data14_4 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2111 1736 (by decide +kernel)) (Block.ok.part holds14_4 0 2958 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1382 2465) (Block.part data14_3 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1382 2465 (by decide +kernel)) (Block.ok.part holds14_3 0 2111 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 659 3188) (Block.part data14_2 0 1382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 659 3188 (by decide +kernel)) (Block.ok.part holds14_2 0 1382 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 659 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.part data13_11 248 3587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_11 248 3587 (by decide +kernel))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 447 3387) (Block.part data13_11 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 447 3387 (by decide +kernel)) (Block.ok.part holds13_11 0 248 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 368 3467) (Block.part data13_10 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 368 3467 (by decide +kernel)) (Block.ok.part holds13_10 0 447 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 206 3628) (Block.part data13_9 0 368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 206 3628 (by decide +kernel)) (Block.ok.part holds13_9 0 368 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_6 3762 72) (Block.add data13_7 (Block.part data13_8 0 206)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3762 72 (by decide +kernel)) (Block.ok.add holds13_7 (Block.ok.part holds13_8 0 206 (by decide +kernel))))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_5 3676 158) (Block.part data13_6 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3676 158 (by decide +kernel)) (Block.ok.part holds13_6 0 3762 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_4 3601 234) (Block.part data13_5 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3601 234 (by decide +kernel)) (Block.ok.part holds13_5 0 3676 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_3 3510 324) (Block.part data13_4 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3510 324 (by decide +kernel)) (Block.ok.part holds13_4 0 3601 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_2 3496 339) (Block.part data13_3 0 3510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 3496 339 (by decide +kernel)) (Block.ok.part holds13_3 0 3510 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 3576 258) (Block.part data13_2 0 3496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3576 258 (by decide +kernel)) (Block.ok.part holds13_2 0 3496 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 3733 101) (Block.part data13_1 0 3576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 3733 101 (by decide +kernel)) (Block.ok.part holds13_1 0 3576 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 3733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 3733 (by decide +kernel))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.part data12_11 551 3188)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 551 3188 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 979 2760) (Block.part data12_11 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 979 2760 (by decide +kernel)) (Block.ok.part holds12_11 0 551 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 1232 2507) (Block.part data12_10 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1232 2507 (by decide +kernel)) (Block.ok.part holds12_10 0 979 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1291 2448) (Block.part data12_9 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1291 2448 (by decide +kernel)) (Block.ok.part holds12_9 0 1232 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1128 2611) (Block.part data12_8 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1128 2611 (by decide +kernel)) (Block.ok.part holds12_8 0 1291 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1040 2698) (Block.part data12_7 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1040 2698 (by decide +kernel)) (Block.ok.part holds12_7 0 1128 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 979 2760) (Block.part data12_6 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 979 2760 (by decide +kernel)) (Block.ok.part holds12_6 0 1040 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 863 2876) (Block.part data12_5 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 863 2876 (by decide +kernel)) (Block.ok.part holds12_5 0 979 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 586 3153) (Block.part data12_4 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 586 3153 (by decide +kernel)) (Block.ok.part holds12_4 0 863 (by decide +kernel)))
