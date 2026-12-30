module

public import PeakReview.Proofs.Edge16S107S009.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,048 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 3333 685) (Block.part data6_9 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3333 685 (by decide +kernel)) (Block.ok.part holds6_9 0 3598 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 3042 976) (Block.part data6_8 0 3333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3042 976 (by decide +kernel)) (Block.ok.part holds6_8 0 3333 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 2597 1421) (Block.part data6_7 0 3042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2597 1421 (by decide +kernel)) (Block.ok.part holds6_7 0 3042 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2082 1936) (Block.part data6_6 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2082 1936 (by decide +kernel)) (Block.ok.part holds6_6 0 2597 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 1687 2330) (Block.part data6_5 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1687 2330 (by decide +kernel)) (Block.ok.part holds6_5 0 2082 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1302 2716) (Block.part data6_4 0 1687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1302 2716 (by decide +kernel)) (Block.ok.part holds6_4 0 1687 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 922 3096) (Block.part data6_3 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 922 3096 (by decide +kernel)) (Block.ok.part holds6_3 0 1302 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 473 3545) (Block.part data6_2 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 473 3545 (by decide +kernel)) (Block.ok.part holds6_2 0 922 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 473 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_20 3760 269) data5_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 3760 269 (by decide +kernel)) holds5_21)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_19 3549 480) (Block.part data5_20 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 3549 480 (by decide +kernel)) (Block.ok.part holds5_20 0 3760 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_18 3382 647) (Block.part data5_19 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3382 647 (by decide +kernel)) (Block.ok.part holds5_19 0 3549 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_17 3267 762) (Block.part data5_18 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 3267 762 (by decide +kernel)) (Block.ok.part holds5_18 0 3382 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_16 3126 903) (Block.part data5_17 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3126 903 (by decide +kernel)) (Block.ok.part holds5_17 0 3267 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_15 2956 1073) (Block.part data5_16 0 3126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2956 1073 (by decide +kernel)) (Block.ok.part holds5_16 0 3126 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_14 2787 1243) (Block.part data5_15 0 2956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 2787 1243 (by decide +kernel)) (Block.ok.part holds5_15 0 2956 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 2442 1587) (Block.part data5_14 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2442 1587 (by decide +kernel)) (Block.ok.part holds5_14 0 2787 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 2146 1883) (Block.part data5_13 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2146 1883 (by decide +kernel)) (Block.ok.part holds5_13 0 2442 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 1850 2179) (Block.part data5_12 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1850 2179 (by decide +kernel)) (Block.ok.part holds5_12 0 2146 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 1428 2601) (Block.part data5_11 0 1850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1428 2601 (by decide +kernel)) (Block.ok.part holds5_11 0 1850 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 1088 2941) (Block.part data5_10 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1088 2941 (by decide +kernel)) (Block.ok.part holds5_10 0 1428 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 571 3458) (Block.part data5_9 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 571 3458 (by decide +kernel)) (Block.ok.part holds5_9 0 1088 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 4009 20) (Block.add data5_7 (Block.part data5_8 0 571)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 4009 20 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 571 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3425 604) (Block.part data5_6 0 4009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3425 604 (by decide +kernel)) (Block.ok.part holds5_6 0 4009 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2775 1254) (Block.part data5_5 0 3425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2775 1254 (by decide +kernel)) (Block.ok.part holds5_5 0 3425 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2197 1832) (Block.part data5_4 0 2775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2197 1832 (by decide +kernel)) (Block.ok.part holds5_4 0 2775 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1589 2440) (Block.part data5_3 0 2197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1589 2440 (by decide +kernel)) (Block.ok.part holds5_3 0 2197 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 861 3168) (Block.part data5_2 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 861 3168 (by decide +kernel)) (Block.ok.part holds5_2 0 1589 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 861 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 3474 510) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 3474 510 (by decide +kernel)) holds4_19)

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2944 1040) (Block.part data4_18 0 3474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2944 1040 (by decide +kernel)) (Block.ok.part holds4_18 0 3474 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 2289 1694) (Block.part data4_17 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 2289 1694 (by decide +kernel)) (Block.ok.part holds4_17 0 2944 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 1813 2171) (Block.part data4_16 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1813 2171 (by decide +kernel)) (Block.ok.part holds4_16 0 2289 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1318 2666) (Block.part data4_15 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1318 2666 (by decide +kernel)) (Block.ok.part holds4_15 0 1813 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 614 3370) (Block.part data4_14 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 614 3370 (by decide +kernel)) (Block.ok.part holds4_14 0 1318 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 3893 91) (Block.add data4_12 (Block.part data4_13 0 614)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3893 91 (by decide +kernel)) (Block.ok.add holds4_12 (Block.ok.part holds4_13 0 614 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 2974 1010) (Block.part data4_11 0 3893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2974 1010 (by decide +kernel)) (Block.ok.part holds4_11 0 3893 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2143 1841) (Block.part data4_10 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2143 1841 (by decide +kernel)) (Block.ok.part holds4_10 0 2974 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1467 2516) (Block.part data4_9 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1467 2516 (by decide +kernel)) (Block.ok.part holds4_9 0 2143 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 658 3326) (Block.part data4_8 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 658 3326 (by decide +kernel)) (Block.ok.part holds4_8 0 1467 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 3930 54) (Block.add data4_6 (Block.part data4_7 0 658)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3930 54 (by decide +kernel)) (Block.ok.add holds4_6 (Block.ok.part holds4_7 0 658 (by decide +kernel))))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3268 715) (Block.part data4_5 0 3930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3268 715 (by decide +kernel)) (Block.ok.part holds4_5 0 3930 (by decide +kernel)))
