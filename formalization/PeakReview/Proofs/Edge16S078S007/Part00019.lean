module

public import PeakReview.Proofs.Edge16S078S007.Part00013

/-! Terminal root 16. The kernel checks every transition on 138,860 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3549 357) (Block.part data3_10 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3549 357 (by decide +kernel)) (Block.ok.part holds3_10 0 3527 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3707 199) (Block.part data3_9 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3707 199 (by decide +kernel)) (Block.ok.part holds3_9 0 3549 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3792 114) (Block.part data3_8 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3792 114 (by decide +kernel)) (Block.ok.part holds3_8 0 3707 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_7 152 3640)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 152 3640 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 368 3538) (Block.part data3_7 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 368 3538 (by decide +kernel)) (Block.ok.part holds3_7 0 152 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 415 3491) (Block.part data3_6 0 368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 415 3491 (by decide +kernel)) (Block.ok.part holds3_6 0 368 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 438 3468) (Block.part data3_5 0 415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 438 3468 (by decide +kernel)) (Block.ok.part holds3_5 0 415 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 454 3452) (Block.part data3_4 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 454 3452 (by decide +kernel)) (Block.ok.part holds3_4 0 438 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 363 3543) (Block.part data3_3 0 454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 363 3543 (by decide +kernel)) (Block.ok.part holds3_3 0 454 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 190 3716) (Block.part data3_2 0 363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 190 3716 (by decide +kernel)) (Block.ok.part holds3_2 0 363 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 190 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 3419 353) data2_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3419 353 (by decide +kernel)) holds2_12)

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 3233 539) (Block.part data2_11 0 3419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3233 539 (by decide +kernel)) (Block.ok.part holds2_11 0 3419 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 2877 895) (Block.part data2_10 0 3233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2877 895 (by decide +kernel)) (Block.ok.part holds2_10 0 3233 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 2473 1299) (Block.part data2_9 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2473 1299 (by decide +kernel)) (Block.ok.part holds2_9 0 2877 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 2175 1597) (Block.part data2_8 0 2473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2175 1597 (by decide +kernel)) (Block.ok.part holds2_8 0 2473 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1923 1848) (Block.part data2_7 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1923 1848 (by decide +kernel)) (Block.ok.part holds2_7 0 2175 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1726 2046) (Block.part data2_6 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1726 2046 (by decide +kernel)) (Block.ok.part holds2_6 0 1923 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1516 2256) (Block.part data2_5 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1516 2256 (by decide +kernel)) (Block.ok.part holds2_5 0 1726 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1217 2555) (Block.part data2_4 0 1516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1217 2555 (by decide +kernel)) (Block.ok.part holds2_4 0 1516 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 846 2926) (Block.part data2_3 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 846 2926 (by decide +kernel)) (Block.ok.part holds2_3 0 1217 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 453 3319) (Block.part data2_2 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 453 3319 (by decide +kernel)) (Block.ok.part holds2_2 0 846 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 453 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 281 3741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 281 3741 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 552 3470) (Block.part data1_11 0 281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 552 3470 (by decide +kernel)) (Block.ok.part holds1_11 0 281 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 760 3262) (Block.part data1_10 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 760 3262 (by decide +kernel)) (Block.ok.part holds1_10 0 552 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 895 3127) (Block.part data1_9 0 760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 895 3127 (by decide +kernel)) (Block.ok.part holds1_9 0 760 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 1014 3008) (Block.part data1_8 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1014 3008 (by decide +kernel)) (Block.ok.part holds1_8 0 895 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1315 2706) (Block.part data1_7 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1315 2706 (by decide +kernel)) (Block.ok.part holds1_7 0 1014 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1637 2385) (Block.part data1_6 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1637 2385 (by decide +kernel)) (Block.ok.part holds1_6 0 1315 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2058 1964) (Block.part data1_5 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2058 1964 (by decide +kernel)) (Block.ok.part holds1_5 0 1637 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2547 1475) (Block.part data1_4 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2547 1475 (by decide +kernel)) (Block.ok.part holds1_4 0 2058 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3042 980) (Block.part data1_3 0 2547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3042 980 (by decide +kernel)) (Block.ok.part holds1_3 0 2547 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3414 608) (Block.part data1_2 0 3042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3414 608 (by decide +kernel)) (Block.ok.part holds1_2 0 3042 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3768 253) (Block.part data1_1 0 3414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3768 253 (by decide +kernel)) (Block.ok.part holds1_1 0 3414 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3768 (by decide +kernel))
