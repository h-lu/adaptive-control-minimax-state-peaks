module

public import PeakReview.Proofs.Edge20S001.Part00041

/-! Terminal root 20. The kernel checks every transition on 164,137 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 273 3650) (Block.part data13_8 0 983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 273 3650 (by decide +kernel)) (Block.ok.part holds13_8 0 983 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3664 259) (Block.add data13_6 (Block.part data13_7 0 273)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3664 259 (by decide +kernel)) (Block.ok.add holds13_6 (Block.ok.part holds13_7 0 273 (by decide +kernel))))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3011 913) (Block.part data13_5 0 3664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3011 913 (by decide +kernel)) (Block.ok.part holds13_5 0 3664 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2443 1481) (Block.part data13_4 0 3011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2443 1481 (by decide +kernel)) (Block.ok.part holds13_4 0 3011 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1624 2299) (Block.part data13_3 0 2443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1624 2299 (by decide +kernel)) (Block.ok.part holds13_3 0 2443 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 675 3249) (Block.part data13_2 0 1624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 675 3249 (by decide +kernel)) (Block.ok.part holds13_2 0 1624 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 675 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_15 3676 225) data12_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3676 225 (by decide +kernel)) holds12_16)

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 3498 403) (Block.part data12_15 0 3676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3498 403 (by decide +kernel)) (Block.ok.part holds12_15 0 3676 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 3336 565) (Block.part data12_14 0 3498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3336 565 (by decide +kernel)) (Block.ok.part holds12_14 0 3498 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 2997 904) (Block.part data12_13 0 3336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2997 904 (by decide +kernel)) (Block.ok.part holds12_13 0 3336 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 2687 1214) (Block.part data12_12 0 2997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2687 1214 (by decide +kernel)) (Block.ok.part holds12_12 0 2997 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 2287 1614) (Block.part data12_11 0 2687))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2287 1614 (by decide +kernel)) (Block.ok.part holds12_11 0 2687 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 1979 1922) (Block.part data12_10 0 2287))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1979 1922 (by decide +kernel)) (Block.ok.part holds12_10 0 2287 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1686 2214) (Block.part data12_9 0 1979))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1686 2214 (by decide +kernel)) (Block.ok.part holds12_9 0 1979 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1478 2423) (Block.part data12_8 0 1686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1478 2423 (by decide +kernel)) (Block.ok.part holds12_8 0 1686 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1361 2540) (Block.part data12_7 0 1478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1361 2540 (by decide +kernel)) (Block.ok.part holds12_7 0 1478 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1097 2804) (Block.part data12_6 0 1361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1097 2804 (by decide +kernel)) (Block.ok.part holds12_6 0 1361 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 813 3088) (Block.part data12_5 0 1097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 813 3088 (by decide +kernel)) (Block.ok.part holds12_5 0 1097 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 664 3237) (Block.part data12_4 0 813))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 664 3237 (by decide +kernel)) (Block.ok.part holds12_4 0 813 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 365 3536) (Block.part data12_3 0 664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 365 3536 (by decide +kernel)) (Block.ok.part holds12_3 0 664 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 44 3857) (Block.part data12_2 0 365))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 44 3857 (by decide +kernel)) (Block.ok.part holds12_2 0 365 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 44))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 44 (by decide +kernel)))

theorem holds10_18 : Block.ok 20 data10_18 :=
  Block.pass (b := (Block.part data11_15 337 3679)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_15 337 3679 (by decide +kernel))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.add (Block.part data11_14 845 3171) (Block.part data11_15 0 337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 845 3171 (by decide +kernel)) (Block.ok.part holds11_15 0 337 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_13 1423 2592) (Block.part data11_14 0 845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1423 2592 (by decide +kernel)) (Block.ok.part holds11_14 0 845 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_12 2039 1977) (Block.part data11_13 0 1423))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 2039 1977 (by decide +kernel)) (Block.ok.part holds11_13 0 1423 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_11 2640 1376) (Block.part data11_12 0 2039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2640 1376 (by decide +kernel)) (Block.ok.part holds11_12 0 2039 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_10 3142 873) (Block.part data11_11 0 2640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3142 873 (by decide +kernel)) (Block.ok.part holds11_11 0 2640 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_9 3735 281) (Block.part data11_10 0 3142))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3735 281 (by decide +kernel)) (Block.ok.part holds11_10 0 3142 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.part data11_9 276 3459)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 276 3459 (by decide +kernel))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_8 769 3246) (Block.part data11_9 0 276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 769 3246 (by decide +kernel)) (Block.ok.part holds11_9 0 276 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_7 1353 2663) (Block.part data11_8 0 769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1353 2663 (by decide +kernel)) (Block.ok.part holds11_8 0 769 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_6 2274 1742) (Block.part data11_7 0 1353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2274 1742 (by decide +kernel)) (Block.ok.part holds11_7 0 1353 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_5 3188 827) (Block.part data11_6 0 2274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3188 827 (by decide +kernel)) (Block.ok.part holds11_6 0 2274 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_4 3973 43) (Block.part data11_5 0 3188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3973 43 (by decide +kernel)) (Block.ok.part holds11_5 0 3188 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.part data11_4 803 3170)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 803 3170 (by decide +kernel))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 1530 2486) (Block.part data11_4 0 803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1530 2486 (by decide +kernel)) (Block.ok.part holds11_4 0 803 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 2236 1779) (Block.part data11_3 0 1530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2236 1779 (by decide +kernel)) (Block.ok.part holds11_3 0 1530 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2713 1303) (Block.part data11_2 0 2236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2713 1303 (by decide +kernel)) (Block.ok.part holds11_2 0 2236 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3189 826) (Block.part data11_1 0 2713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3189 826 (by decide +kernel)) (Block.ok.part holds11_1 0 2713 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3189)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3189 (by decide +kernel))
