module

public import PeakReview.Proofs.Edge16S104S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,064 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_8 511 3170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 511 3170 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 1329 2642) (Block.part data8_8 0 511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1329 2642 (by decide +kernel)) (Block.ok.part holds8_8 0 511 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 2118 1853) (Block.part data8_7 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2118 1853 (by decide +kernel)) (Block.ok.part holds8_7 0 1329 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 2954 1017) (Block.part data8_6 0 2118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2954 1017 (by decide +kernel)) (Block.ok.part holds8_6 0 2118 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 3957 14) (Block.part data8_5 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3957 14 (by decide +kernel)) (Block.ok.part holds8_5 0 2954 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_4 1215 2742)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1215 2742 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2243 1728) (Block.part data8_4 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2243 1728 (by decide +kernel)) (Block.ok.part holds8_4 0 1215 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 3321 650) (Block.part data8_3 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3321 650 (by decide +kernel)) (Block.ok.part holds8_3 0 2243 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 491 2830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 491 2830 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1669 2302) (Block.part data8_2 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1669 2302 (by decide +kernel)) (Block.ok.part holds8_2 0 491 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2790 1180) (Block.part data8_1 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2790 1180 (by decide +kernel)) (Block.ok.part holds8_1 0 1669 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2790 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.part data7_22 841 3177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_22 841 3177 (by decide +kernel))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_21 1746 2272) (Block.part data7_22 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1746 2272 (by decide +kernel)) (Block.ok.part holds7_22 0 841 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_20 2744 1274) (Block.part data7_21 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2744 1274 (by decide +kernel)) (Block.ok.part holds7_21 0 1746 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_19 3735 283) (Block.part data7_20 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 3735 283 (by decide +kernel)) (Block.ok.part holds7_20 0 2744 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.part data7_19 666 3069)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_19 666 3069 (by decide +kernel))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_18 1409 2609) (Block.part data7_19 0 666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1409 2609 (by decide +kernel)) (Block.ok.part holds7_19 0 666 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_17 2141 1877) (Block.part data7_18 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2141 1877 (by decide +kernel)) (Block.ok.part holds7_18 0 1409 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_16 2755 1263) (Block.part data7_17 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2755 1263 (by decide +kernel)) (Block.ok.part holds7_17 0 2141 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_15 3247 771) (Block.part data7_16 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3247 771 (by decide +kernel)) (Block.ok.part holds7_16 0 2755 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_14 3706 312) (Block.part data7_15 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3706 312 (by decide +kernel)) (Block.ok.part holds7_15 0 3247 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.part data7_14 226 3480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_14 226 3480 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_13 742 3276) (Block.part data7_14 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 742 3276 (by decide +kernel)) (Block.ok.part holds7_14 0 226 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 1080 2938) (Block.part data7_13 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1080 2938 (by decide +kernel)) (Block.ok.part holds7_13 0 742 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 1537 2480) (Block.part data7_12 0 1080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1537 2480 (by decide +kernel)) (Block.ok.part holds7_12 0 1080 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_10 1806 2212) (Block.part data7_11 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1806 2212 (by decide +kernel)) (Block.ok.part holds7_11 0 1537 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 2089 1929) (Block.part data7_10 0 1806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2089 1929 (by decide +kernel)) (Block.ok.part holds7_10 0 1806 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 2377 1641) (Block.part data7_9 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2377 1641 (by decide +kernel)) (Block.ok.part holds7_9 0 2089 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 2728 1290) (Block.part data7_8 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2728 1290 (by decide +kernel)) (Block.ok.part holds7_8 0 2377 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3189 829) (Block.part data7_7 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3189 829 (by decide +kernel)) (Block.ok.part holds7_7 0 2728 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3757 261) (Block.part data7_6 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3757 261 (by decide +kernel)) (Block.ok.part holds7_6 0 3189 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_5 245 3512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 245 3512 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 647 3371) (Block.part data7_5 0 245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 647 3371 (by decide +kernel)) (Block.ok.part holds7_5 0 245 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1174 2844) (Block.part data7_4 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1174 2844 (by decide +kernel)) (Block.ok.part holds7_4 0 647 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1774 2244) (Block.part data7_3 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1774 2244 (by decide +kernel)) (Block.ok.part holds7_3 0 1174 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2500 1518) (Block.part data7_2 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2500 1518 (by decide +kernel)) (Block.ok.part holds7_2 0 1774 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3302 715) (Block.part data7_1 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3302 715 (by decide +kernel)) (Block.ok.part holds7_1 0 2500 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3302)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3302 (by decide +kernel))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_25 3765 160) data6_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3765 160 (by decide +kernel)) holds6_26)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_24 3624 301) (Block.part data6_25 0 3765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3624 301 (by decide +kernel)) (Block.ok.part holds6_25 0 3765 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_23 3491 434) (Block.part data6_24 0 3624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 3491 434 (by decide +kernel)) (Block.ok.part holds6_24 0 3624 (by decide +kernel)))
