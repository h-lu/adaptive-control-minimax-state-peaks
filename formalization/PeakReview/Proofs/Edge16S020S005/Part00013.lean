module

public import PeakReview.Proofs.Edge16S020S005.Part00006

/-! Terminal root 16. The kernel checks every transition on 158,461 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 126 3728) (Block.part data4_6 0 144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 126 3728 (by decide +kernel)) (Block.ok.part holds4_6 0 144 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 72 3781) (Block.part data4_5 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 72 3781 (by decide +kernel)) (Block.ok.part holds4_5 0 126 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3788 65) (Block.add data4_3 (Block.part data4_4 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3788 65 (by decide +kernel)) (Block.ok.add holds4_3 (Block.ok.part holds4_4 0 72 (by decide +kernel))))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3703 151) (Block.part data4_2 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3703 151 (by decide +kernel)) (Block.ok.part holds4_2 0 3788 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3771 82) (Block.part data4_1 0 3703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3771 82 (by decide +kernel)) (Block.ok.part holds4_1 0 3703 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3771)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3771 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.part data3_13 302 3457)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_13 302 3457 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 525 3233) (Block.part data3_13 0 302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 525 3233 (by decide +kernel)) (Block.ok.part holds3_13 0 302 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 616 3142) (Block.part data3_12 0 525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 616 3142 (by decide +kernel)) (Block.ok.part holds3_12 0 525 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 691 3068) (Block.part data3_11 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 691 3068 (by decide +kernel)) (Block.ok.part holds3_11 0 616 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 626 3132) (Block.part data3_10 0 691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 626 3132 (by decide +kernel)) (Block.ok.part holds3_10 0 691 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 455 3303) (Block.part data3_9 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 455 3303 (by decide +kernel)) (Block.ok.part holds3_9 0 626 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 430 3328) (Block.part data3_8 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 430 3328 (by decide +kernel)) (Block.ok.part holds3_8 0 455 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 473 3286) (Block.part data3_7 0 430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 473 3286 (by decide +kernel)) (Block.ok.part holds3_7 0 430 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 485 3273) (Block.part data3_6 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 485 3273 (by decide +kernel)) (Block.ok.part holds3_6 0 473 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 383 3375) (Block.part data3_5 0 485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 383 3375 (by decide +kernel)) (Block.ok.part holds3_5 0 485 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 182 3577) (Block.part data3_4 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 182 3577 (by decide +kernel)) (Block.ok.part holds3_4 0 383 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 62 3696) (Block.part data3_3 0 182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 62 3696 (by decide +kernel)) (Block.ok.part holds3_3 0 182 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3739 19) (Block.add data3_1 (Block.part data3_2 0 62)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3739 19 (by decide +kernel)) (Block.ok.add holds3_1 (Block.ok.part holds3_2 0 62 (by decide +kernel))))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3739 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_13 370 3443)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_13 370 3443 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 287 3525) (Block.part data2_13 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 287 3525 (by decide +kernel)) (Block.ok.part holds2_13 0 370 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 109 3703) (Block.part data2_12 0 287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 109 3703 (by decide +kernel)) (Block.ok.part holds2_12 0 287 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 3689 123) (Block.add data2_10 (Block.part data2_11 0 109)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3689 123 (by decide +kernel)) (Block.ok.add holds2_10 (Block.ok.part holds2_11 0 109 (by decide +kernel))))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 3416 396) (Block.part data2_9 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3416 396 (by decide +kernel)) (Block.ok.part holds2_9 0 3689 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3111 701) (Block.part data2_8 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3111 701 (by decide +kernel)) (Block.ok.part holds2_8 0 3416 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2590 1222) (Block.part data2_7 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2590 1222 (by decide +kernel)) (Block.ok.part holds2_7 0 3111 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2097 1715) (Block.part data2_6 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2097 1715 (by decide +kernel)) (Block.ok.part holds2_6 0 2590 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1563 2249) (Block.part data2_5 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1563 2249 (by decide +kernel)) (Block.ok.part holds2_5 0 2097 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 938 2874) (Block.part data2_4 0 1563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 938 2874 (by decide +kernel)) (Block.ok.part holds2_4 0 1563 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 510 3302) (Block.part data2_3 0 938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 510 3302 (by decide +kernel)) (Block.ok.part holds2_3 0 938 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 274 3538) (Block.part data2_2 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 274 3538 (by decide +kernel)) (Block.ok.part holds2_2 0 510 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 274 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_12 734 3019)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_12 734 3019 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 1307 2445) (Block.part data1_12 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 1307 2445 (by decide +kernel)) (Block.ok.part holds1_12 0 734 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 1463 2290) (Block.part data1_11 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 1463 2290 (by decide +kernel)) (Block.ok.part holds1_11 0 1307 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 1466 2286) (Block.part data1_10 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1466 2286 (by decide +kernel)) (Block.ok.part holds1_10 0 1463 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 1699 2054) (Block.part data1_9 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1699 2054 (by decide +kernel)) (Block.ok.part holds1_9 0 1466 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 1723 2029) (Block.part data1_8 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1723 2029 (by decide +kernel)) (Block.ok.part holds1_8 0 1699 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1716 2037) (Block.part data1_7 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1716 2037 (by decide +kernel)) (Block.ok.part holds1_7 0 1723 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1486 2266) (Block.part data1_6 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1486 2266 (by decide +kernel)) (Block.ok.part holds1_6 0 1716 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1278 2475) (Block.part data1_5 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1278 2475 (by decide +kernel)) (Block.ok.part holds1_5 0 1486 (by decide +kernel)))
