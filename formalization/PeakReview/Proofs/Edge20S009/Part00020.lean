module

public import PeakReview.Proofs.Edge20S009.Part00013

/-! Terminal root 20. The kernel checks every transition on 167,968 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2602 1377) (Block.part data21_10 0 1422))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2602 1377 (by decide +kernel)) (Block.ok.part holds21_10 0 1422 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 3881 98) (Block.part data21_9 0 2602))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3881 98 (by decide +kernel)) (Block.ok.part holds21_9 0 2602 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_8 1123 2758)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 1123 2758 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 2453 1525) (Block.part data21_8 0 1123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2453 1525 (by decide +kernel)) (Block.ok.part holds21_8 0 1123 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 3644 335) (Block.part data21_7 0 2453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3644 335 (by decide +kernel)) (Block.ok.part holds21_7 0 2453 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.part data21_6 747 2897)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 747 2897 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 1934 2045) (Block.part data21_6 0 747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1934 2045 (by decide +kernel)) (Block.ok.part holds21_6 0 747 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2726 1253) (Block.part data21_5 0 1934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2726 1253 (by decide +kernel)) (Block.ok.part holds21_5 0 1934 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3432 546) (Block.part data21_4 0 2726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3432 546 (by decide +kernel)) (Block.ok.part holds21_4 0 2726 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.part data21_3 336 3096)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 336 3096 (by decide +kernel))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 936 3043) (Block.part data21_3 0 336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 936 3043 (by decide +kernel)) (Block.ok.part holds21_3 0 336 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1890 2089) (Block.part data21_2 0 936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1890 2089 (by decide +kernel)) (Block.ok.part holds21_2 0 936 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2885 1093) (Block.part data21_1 0 1890))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2885 1093 (by decide +kernel)) (Block.ok.part holds21_1 0 1890 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2885)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2885 (by decide +kernel))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.part data20_26 701 3305)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_26 701 3305 (by decide +kernel))

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_25 1399 2607) (Block.part data20_26 0 701))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1399 2607 (by decide +kernel)) (Block.ok.part holds20_26 0 701 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_24 2011 1994) (Block.part data20_25 0 1399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2011 1994 (by decide +kernel)) (Block.ok.part holds20_25 0 1399 (by decide +kernel)))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_23 2603 1403) (Block.part data20_24 0 2011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2603 1403 (by decide +kernel)) (Block.ok.part holds20_24 0 2011 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_22 3249 757) (Block.part data20_23 0 2603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3249 757 (by decide +kernel)) (Block.ok.part holds20_23 0 2603 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_21 3965 40) (Block.part data20_22 0 3249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3965 40 (by decide +kernel)) (Block.ok.part holds20_22 0 3249 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.part data20_21 911 3054)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_21 911 3054 (by decide +kernel))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_20 1756 2250) (Block.part data20_21 0 911))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1756 2250 (by decide +kernel)) (Block.ok.part holds20_21 0 911 (by decide +kernel)))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_19 2610 1396) (Block.part data20_20 0 1756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2610 1396 (by decide +kernel)) (Block.ok.part holds20_20 0 1756 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_18 3387 618) (Block.part data20_19 0 2610))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3387 618 (by decide +kernel)) (Block.ok.part holds20_19 0 2610 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.part data20_18 119 3268)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 119 3268 (by decide +kernel))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_17 742 3264) (Block.part data20_18 0 119))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 742 3264 (by decide +kernel)) (Block.ok.part holds20_18 0 119 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_16 1603 2402) (Block.part data20_17 0 742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1603 2402 (by decide +kernel)) (Block.ok.part holds20_17 0 742 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_15 2376 1630) (Block.part data20_16 0 1603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2376 1630 (by decide +kernel)) (Block.ok.part holds20_16 0 1603 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_14 3078 928) (Block.part data20_15 0 2376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3078 928 (by decide +kernel)) (Block.ok.part holds20_15 0 2376 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 3905 100) (Block.part data20_14 0 3078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3905 100 (by decide +kernel)) (Block.ok.part holds20_14 0 3078 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.part data20_13 824 3081)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_13 824 3081 (by decide +kernel))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_12 2030 1976) (Block.part data20_13 0 824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2030 1976 (by decide +kernel)) (Block.ok.part holds20_13 0 824 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_11 3327 679) (Block.part data20_12 0 2030))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3327 679 (by decide +kernel)) (Block.ok.part holds20_12 0 2030 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.part data20_11 511 2816)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 511 2816 (by decide +kernel))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 1623 2382) (Block.part data20_11 0 511))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1623 2382 (by decide +kernel)) (Block.ok.part holds20_11 0 511 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 2656 1350) (Block.part data20_10 0 1623))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2656 1350 (by decide +kernel)) (Block.ok.part holds20_10 0 1623 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 3515 490) (Block.part data20_9 0 2656))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3515 490 (by decide +kernel)) (Block.ok.part holds20_9 0 2656 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.part data20_8 314 3201)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 314 3201 (by decide +kernel))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 1066 2940) (Block.part data20_8 0 314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1066 2940 (by decide +kernel)) (Block.ok.part holds20_8 0 314 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 1832 2174) (Block.part data20_7 0 1066))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1832 2174 (by decide +kernel)) (Block.ok.part holds20_7 0 1066 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2662 1343) (Block.part data20_6 0 1832))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2662 1343 (by decide +kernel)) (Block.ok.part holds20_6 0 1832 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3344 662) (Block.part data20_5 0 2662))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3344 662 (by decide +kernel)) (Block.ok.part holds20_5 0 2662 (by decide +kernel)))
