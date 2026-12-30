module

public import PeakReview.Proofs.Edge16S107S007.Part00027

/-! Terminal root 16. The kernel checks every transition on 159,764 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 3276 721) (Block.part data4_6 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3276 721 (by decide +kernel)) (Block.ok.part holds4_6 0 3925 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2588 1409) (Block.part data4_5 0 3276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2588 1409 (by decide +kernel)) (Block.ok.part holds4_5 0 3276 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2056 1942) (Block.part data4_4 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2056 1942 (by decide +kernel)) (Block.ok.part holds4_4 0 2588 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1324 2673) (Block.part data4_3 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1324 2673 (by decide +kernel)) (Block.ok.part holds4_3 0 2056 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 643 3354) (Block.part data4_2 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 643 3354 (by decide +kernel)) (Block.ok.part holds4_2 0 1324 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 643 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_16 3107 713) data3_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 3107 713 (by decide +kernel)) holds3_17)

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 2476 1344) (Block.part data3_16 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2476 1344 (by decide +kernel)) (Block.ok.part holds3_16 0 3107 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 1780 2040) (Block.part data3_15 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 1780 2040 (by decide +kernel)) (Block.ok.part holds3_15 0 2476 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_13 1078 2742) (Block.part data3_14 0 1780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1078 2742 (by decide +kernel)) (Block.ok.part holds3_14 0 1780 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_12 301 3518) (Block.part data3_13 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 301 3518 (by decide +kernel)) (Block.ok.part holds3_13 0 1078 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 3231 589) (Block.add data3_11 (Block.part data3_12 0 301)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3231 589 (by decide +kernel)) (Block.ok.add holds3_11 (Block.ok.part holds3_12 0 301 (by decide +kernel))))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 2354 1466) (Block.part data3_10 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2354 1466 (by decide +kernel)) (Block.ok.part holds3_10 0 3231 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 1589 2231) (Block.part data3_9 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1589 2231 (by decide +kernel)) (Block.ok.part holds3_9 0 2354 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 716 3104) (Block.part data3_8 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 716 3104 (by decide +kernel)) (Block.ok.part holds3_8 0 1589 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 3806 14) (Block.add data3_6 (Block.part data3_7 0 716)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3806 14 (by decide +kernel)) (Block.ok.add holds3_6 (Block.ok.part holds3_7 0 716 (by decide +kernel))))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 3013 807) (Block.part data3_5 0 3806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3013 807 (by decide +kernel)) (Block.ok.part holds3_5 0 3806 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 2199 1621) (Block.part data3_4 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2199 1621 (by decide +kernel)) (Block.ok.part holds3_4 0 3013 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1486 2334) (Block.part data3_3 0 2199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1486 2334 (by decide +kernel)) (Block.ok.part holds3_3 0 2199 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 775 3045) (Block.part data3_2 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 775 3045 (by decide +kernel)) (Block.ok.part holds3_2 0 1486 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 775 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 3367 423) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3367 423 (by decide +kernel)) holds2_14)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 2802 988) (Block.part data2_13 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2802 988 (by decide +kernel)) (Block.ok.part holds2_13 0 3367 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 2251 1540) (Block.part data2_12 0 2802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2251 1540 (by decide +kernel)) (Block.ok.part holds2_12 0 2802 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 1687 2103) (Block.part data2_11 0 2251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1687 2103 (by decide +kernel)) (Block.ok.part holds2_11 0 2251 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 1050 2740) (Block.part data2_10 0 1687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1050 2740 (by decide +kernel)) (Block.ok.part holds2_10 0 1687 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_8 426 3364) (Block.part data2_9 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 426 3364 (by decide +kernel)) (Block.ok.part holds2_9 0 1050 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 3532 258) (Block.add data2_7 (Block.part data2_8 0 426)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3532 258 (by decide +kernel)) (Block.ok.add holds2_7 (Block.ok.part holds2_8 0 426 (by decide +kernel))))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2845 945) (Block.part data2_6 0 3532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2845 945 (by decide +kernel)) (Block.ok.part holds2_6 0 3532 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 2313 1477) (Block.part data2_5 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2313 1477 (by decide +kernel)) (Block.ok.part holds2_5 0 2845 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1755 2036) (Block.part data2_4 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1755 2036 (by decide +kernel)) (Block.ok.part holds2_4 0 2313 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1302 2488) (Block.part data2_3 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1302 2488 (by decide +kernel)) (Block.ok.part holds2_3 0 1755 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 626 3164) (Block.part data2_2 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 626 3164 (by decide +kernel)) (Block.ok.part holds2_2 0 1302 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 626 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_11 3734 78) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3734 78 (by decide +kernel)) holds1_12)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 3406 406) (Block.part data1_11 0 3734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3406 406 (by decide +kernel)) (Block.ok.part holds1_11 0 3734 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3269 543) (Block.part data1_10 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3269 543 (by decide +kernel)) (Block.ok.part holds1_10 0 3406 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3309 503) (Block.part data1_9 0 3269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3309 503 (by decide +kernel)) (Block.ok.part holds1_9 0 3269 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 3391 421) (Block.part data1_8 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3391 421 (by decide +kernel)) (Block.ok.part holds1_8 0 3309 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3365 447) (Block.part data1_7 0 3391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3365 447 (by decide +kernel)) (Block.ok.part holds1_7 0 3391 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3294 518) (Block.part data1_6 0 3365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3294 518 (by decide +kernel)) (Block.ok.part holds1_6 0 3365 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3203 609) (Block.part data1_5 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3203 609 (by decide +kernel)) (Block.ok.part holds1_5 0 3294 (by decide +kernel)))
