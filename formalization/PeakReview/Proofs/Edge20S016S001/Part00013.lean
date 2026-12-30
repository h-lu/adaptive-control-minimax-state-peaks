module

public import PeakReview.Proofs.Edge20S016S001.Part00006

/-! Terminal root 20. The kernel checks every transition on 163,910 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_10 : Block.ok 20 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 3647 80) data5_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3647 80 (by decide +kernel)) holds5_10)

theorem holds4_9 : Block.ok 20 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 3442 285) (Block.part data5_9 0 3647))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3442 285 (by decide +kernel)) (Block.ok.part holds5_9 0 3647 (by decide +kernel)))

theorem holds4_8 : Block.ok 20 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 3299 428) (Block.part data5_8 0 3442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3299 428 (by decide +kernel)) (Block.ok.part holds5_8 0 3442 (by decide +kernel)))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 3083 644) (Block.part data5_7 0 3299))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3083 644 (by decide +kernel)) (Block.ok.part holds5_7 0 3299 (by decide +kernel)))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 3005 722) (Block.part data5_6 0 3083))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3005 722 (by decide +kernel)) (Block.ok.part holds5_6 0 3083 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 3235 492) (Block.part data5_5 0 3005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3235 492 (by decide +kernel)) (Block.ok.part holds5_5 0 3005 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 3216 511) (Block.part data5_4 0 3235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3216 511 (by decide +kernel)) (Block.ok.part holds5_4 0 3235 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 3302 425) (Block.part data5_3 0 3216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3302 425 (by decide +kernel)) (Block.ok.part holds5_3 0 3216 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 3426 301) (Block.part data5_2 0 3302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3426 301 (by decide +kernel)) (Block.ok.part holds5_2 0 3302 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3695 32) (Block.part data5_1 0 3426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3695 32 (by decide +kernel)) (Block.ok.part holds5_1 0 3426 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3695)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3695 (by decide +kernel))

theorem holds3_11 : Block.ok 20 data3_11 :=
  Block.pass (b := (Block.part data4_10 336 3568)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 336 3568 (by decide +kernel))

theorem holds3_10 : Block.ok 20 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 768 3135) (Block.part data4_10 0 336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 768 3135 (by decide +kernel)) (Block.ok.part holds4_10 0 336 (by decide +kernel)))

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 1362 2541) (Block.part data4_9 0 768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1362 2541 (by decide +kernel)) (Block.ok.part holds4_9 0 768 (by decide +kernel)))

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 1922 1982) (Block.part data4_8 0 1362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1922 1982 (by decide +kernel)) (Block.ok.part holds4_8 0 1362 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 2218 1685) (Block.part data4_7 0 1922))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2218 1685 (by decide +kernel)) (Block.ok.part holds4_7 0 1922 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 2600 1303) (Block.part data4_6 0 2218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2600 1303 (by decide +kernel)) (Block.ok.part holds4_6 0 2218 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 2877 1026) (Block.part data4_5 0 2600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2877 1026 (by decide +kernel)) (Block.ok.part holds4_5 0 2600 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 3080 824) (Block.part data4_4 0 2877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3080 824 (by decide +kernel)) (Block.ok.part holds4_4 0 2877 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3119 784) (Block.part data4_3 0 3080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3119 784 (by decide +kernel)) (Block.ok.part holds4_3 0 3080 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3402 501) (Block.part data4_2 0 3119))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3402 501 (by decide +kernel)) (Block.ok.part holds4_2 0 3119 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3681 222) (Block.part data4_1 0 3402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3681 222 (by decide +kernel)) (Block.ok.part holds4_1 0 3402 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3681)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3681 (by decide +kernel))

theorem holds2_10 : Block.ok 20 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 3222 559) data3_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3222 559 (by decide +kernel)) holds3_11)

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 2953 828) (Block.part data3_10 0 3222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2953 828 (by decide +kernel)) (Block.ok.part holds3_10 0 3222 (by decide +kernel)))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 2681 1100) (Block.part data3_9 0 2953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2681 1100 (by decide +kernel)) (Block.ok.part holds3_9 0 2953 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2517 1265) (Block.part data3_8 0 2681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2517 1265 (by decide +kernel)) (Block.ok.part holds3_8 0 2681 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2161 1620) (Block.part data3_7 0 2517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2161 1620 (by decide +kernel)) (Block.ok.part holds3_7 0 2517 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1783 1998) (Block.part data3_6 0 2161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1783 1998 (by decide +kernel)) (Block.ok.part holds3_6 0 2161 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1462 2319) (Block.part data3_5 0 1783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1462 2319 (by decide +kernel)) (Block.ok.part holds3_5 0 1783 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 939 2843) (Block.part data3_4 0 1462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 939 2843 (by decide +kernel)) (Block.ok.part holds3_4 0 1462 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 590 3191) (Block.part data3_3 0 939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 590 3191 (by decide +kernel)) (Block.ok.part holds3_3 0 939 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 346 3435) (Block.part data3_2 0 590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 346 3435 (by decide +kernel)) (Block.ok.part holds3_2 0 590 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 346 (by decide +kernel)))

theorem holds1_10 : Block.ok 20 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3782 204) data2_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3782 204 (by decide +kernel)) holds2_10)

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3673 313) (Block.part data2_9 0 3782))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3673 313 (by decide +kernel)) (Block.ok.part holds2_9 0 3782 (by decide +kernel)))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 3729 257) (Block.part data2_8 0 3673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3729 257 (by decide +kernel)) (Block.ok.part holds2_8 0 3673 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3829 157) (Block.part data2_7 0 3729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3829 157 (by decide +kernel)) (Block.ok.part holds2_7 0 3729 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3796 189) (Block.part data2_6 0 3829))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3796 189 (by decide +kernel)) (Block.ok.part holds2_6 0 3829 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3636 350) (Block.part data2_5 0 3796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3636 350 (by decide +kernel)) (Block.ok.part holds2_5 0 3796 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3632 354) (Block.part data2_4 0 3636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3632 354 (by decide +kernel)) (Block.ok.part holds2_4 0 3636 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3702 284) (Block.part data2_3 0 3632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3702 284 (by decide +kernel)) (Block.ok.part holds2_3 0 3632 (by decide +kernel)))
