module

public import PeakReview.Proofs.Edge16S086S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 145,731 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3375 397) (Block.part data4_1 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3375 397 (by decide +kernel)) (Block.ok.part holds4_1 0 2918 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3375 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 3099 663) data3_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3099 663 (by decide +kernel)) holds3_13)

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 2324 1438) (Block.part data3_12 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2324 1438 (by decide +kernel)) (Block.ok.part holds3_12 0 3099 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 1733 2029) (Block.part data3_11 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 1733 2029 (by decide +kernel)) (Block.ok.part holds3_11 0 2324 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 1178 2585) (Block.part data3_10 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1178 2585 (by decide +kernel)) (Block.ok.part holds3_10 0 1733 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 609 3153) (Block.part data3_9 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 609 3153 (by decide +kernel)) (Block.ok.part holds3_9 0 1178 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 62 3700) (Block.part data3_8 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 62 3700 (by decide +kernel)) (Block.ok.part holds3_8 0 609 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 3327 435) (Block.add data3_6 (Block.part data3_7 0 62)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3327 435 (by decide +kernel)) (Block.ok.add holds3_6 (Block.ok.part holds3_7 0 62 (by decide +kernel))))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 2642 1121) (Block.part data3_5 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2642 1121 (by decide +kernel)) (Block.ok.part holds3_5 0 3327 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 2008 1754) (Block.part data3_4 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2008 1754 (by decide +kernel)) (Block.ok.part holds3_4 0 2642 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1325 2437) (Block.part data3_3 0 2008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1325 2437 (by decide +kernel)) (Block.ok.part holds3_3 0 2008 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 666 3096) (Block.part data3_2 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 666 3096 (by decide +kernel)) (Block.ok.part holds3_2 0 1325 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 666 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_11 141 3890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 141 3890 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 238 3792) (Block.part data2_11 0 141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 238 3792 (by decide +kernel)) (Block.ok.part holds2_11 0 141 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 253 3777) (Block.part data2_10 0 238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 253 3777 (by decide +kernel)) (Block.ok.part holds2_10 0 238 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 348 3682) (Block.part data2_9 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 348 3682 (by decide +kernel)) (Block.ok.part holds2_9 0 253 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 543 3487) (Block.part data2_8 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 543 3487 (by decide +kernel)) (Block.ok.part holds2_8 0 348 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 473 3557) (Block.part data2_7 0 543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 473 3557 (by decide +kernel)) (Block.ok.part holds2_7 0 543 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 529 3502) (Block.part data2_6 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 529 3502 (by decide +kernel)) (Block.ok.part holds2_6 0 473 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 498 3532) (Block.part data2_5 0 529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 498 3532 (by decide +kernel)) (Block.ok.part holds2_5 0 529 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 457 3573) (Block.part data2_4 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 457 3573 (by decide +kernel)) (Block.ok.part holds2_4 0 498 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 381 3649) (Block.part data2_3 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 381 3649 (by decide +kernel)) (Block.ok.part holds2_3 0 457 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 190 3840) (Block.part data2_2 0 381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 190 3840 (by decide +kernel)) (Block.ok.part holds2_2 0 381 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 190 (by decide +kernel)))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_11 123 3602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 123 3602 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 250 3474) (Block.part data1_11 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 250 3474 (by decide +kernel)) (Block.ok.part holds1_11 0 123 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 390 3334) (Block.part data1_10 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 390 3334 (by decide +kernel)) (Block.ok.part holds1_10 0 250 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 585 3139) (Block.part data1_9 0 390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 585 3139 (by decide +kernel)) (Block.ok.part holds1_9 0 390 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 651 3073) (Block.part data1_8 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 651 3073 (by decide +kernel)) (Block.ok.part holds1_8 0 585 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 797 2927) (Block.part data1_7 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 797 2927 (by decide +kernel)) (Block.ok.part holds1_7 0 651 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 784 2941) (Block.part data1_6 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 784 2941 (by decide +kernel)) (Block.ok.part holds1_6 0 797 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 661 3063) (Block.part data1_5 0 784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 661 3063 (by decide +kernel)) (Block.ok.part holds1_5 0 784 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 455 3269) (Block.part data1_4 0 661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 455 3269 (by decide +kernel)) (Block.ok.part holds1_4 0 661 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 263 3461) (Block.part data1_3 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 263 3461 (by decide +kernel)) (Block.ok.part holds1_3 0 455 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 137 3587) (Block.part data1_2 0 263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 137 3587 (by decide +kernel)) (Block.ok.part holds1_2 0 263 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 137 (by decide +kernel)))
