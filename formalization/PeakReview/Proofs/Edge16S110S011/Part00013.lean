module

public import PeakReview.Proofs.Edge16S110S011.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,307 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.add (Block.part data10_15 2876 1082) (Block.part data10_16 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 2876 1082 (by decide +kernel)) (Block.ok.part holds10_16 0 1301 (by decide +kernel)))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.part data10_15 192 2684)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 192 2684 (by decide +kernel))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.add (Block.part data10_14 1365 2592) (Block.part data10_15 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 1365 2592 (by decide +kernel)) (Block.ok.part holds10_15 0 192 (by decide +kernel)))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_13 2725 1233) (Block.part data10_14 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2725 1233 (by decide +kernel)) (Block.ok.part holds10_14 0 1365 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_13 30 2695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_13 30 2695 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.add (Block.part data10_12 1216 2742) (Block.part data10_13 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1216 2742 (by decide +kernel)) (Block.ok.part holds10_13 0 30 (by decide +kernel)))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_11 2477 1481) (Block.part data10_12 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2477 1481 (by decide +kernel)) (Block.ok.part holds10_12 0 1216 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.part data10_11 90 2387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 90 2387 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_10 1653 2304) (Block.part data10_11 0 90))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 1653 2304 (by decide +kernel)) (Block.ok.part holds10_11 0 90 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_9 3249 709) (Block.part data10_10 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3249 709 (by decide +kernel)) (Block.ok.part holds10_10 0 1653 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_9 1024 2225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1024 2225 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_8 2764 1194) (Block.part data10_9 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2764 1194 (by decide +kernel)) (Block.ok.part holds10_9 0 1024 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_8 466 2298)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 466 2298 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_7 2051 1906) (Block.part data10_8 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2051 1906 (by decide +kernel)) (Block.ok.part holds10_8 0 466 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_6 3849 109) (Block.part data10_7 0 2051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3849 109 (by decide +kernel)) (Block.ok.part holds10_7 0 2051 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_6 1749 2100)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1749 2100 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_5 3548 410) (Block.part data10_6 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3548 410 (by decide +kernel)) (Block.ok.part holds10_6 0 1749 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_5 1396 2152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1396 2152 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 3106 852) (Block.part data10_5 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3106 852 (by decide +kernel)) (Block.ok.part holds10_5 0 1396 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 822 2284)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 822 2284 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2665 1292) (Block.part data10_4 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2665 1292 (by decide +kernel)) (Block.ok.part holds10_4 0 822 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 757 1908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 757 1908 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2850 1108) (Block.part data10_3 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2850 1108 (by decide +kernel)) (Block.ok.part holds10_3 0 757 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 877 1973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 877 1973 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2651 1307) (Block.part data10_2 0 877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2651 1307 (by decide +kernel)) (Block.ok.part holds10_2 0 877 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 424 2227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 424 2227 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2220 1737) (Block.part data10_1 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2220 1737 (by decide +kernel)) (Block.ok.part holds10_1 0 424 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2220)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2220 (by decide +kernel))

theorem holds8_40 : Block.ok 16 data8_40 :=
  Block.pass (b := (Block.part data9_30 735 3262)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_30 735 3262 (by decide +kernel))

theorem holds8_39 : Block.ok 16 data8_39 :=
  Block.pass (b := (Block.add (Block.part data9_29 1704 2293) (Block.part data9_30 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_29 1704 2293 (by decide +kernel)) (Block.ok.part holds9_30 0 735 (by decide +kernel)))

theorem holds8_38 : Block.ok 16 data8_38 :=
  Block.pass (b := (Block.add (Block.part data9_28 2626 1371) (Block.part data9_29 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_28 2626 1371 (by decide +kernel)) (Block.ok.part holds9_29 0 1704 (by decide +kernel)))

theorem holds8_37 : Block.ok 16 data8_37 :=
  Block.pass (b := (Block.add (Block.part data9_27 3578 418) (Block.part data9_28 0 2626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_27 3578 418 (by decide +kernel)) (Block.ok.part holds9_28 0 2626 (by decide +kernel)))

theorem holds8_36 : Block.ok 16 data8_36 :=
  Block.pass (b := (Block.part data9_27 416 3162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_27 416 3162 (by decide +kernel))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.add (Block.part data9_26 1263 2734) (Block.part data9_27 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 1263 2734 (by decide +kernel)) (Block.ok.part holds9_27 0 416 (by decide +kernel)))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.add (Block.part data9_25 2174 1823) (Block.part data9_26 0 1263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 2174 1823 (by decide +kernel)) (Block.ok.part holds9_26 0 1263 (by decide +kernel)))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_24 2979 1017) (Block.part data9_25 0 2174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 2979 1017 (by decide +kernel)) (Block.ok.part holds9_25 0 2174 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_23 3876 121) (Block.part data9_24 0 2979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 3876 121 (by decide +kernel)) (Block.ok.part holds9_24 0 2979 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_23 892 2984)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_23 892 2984 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_22 1860 2137) (Block.part data9_23 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 1860 2137 (by decide +kernel)) (Block.ok.part holds9_23 0 892 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_21 2822 1174) (Block.part data9_22 0 1860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 2822 1174 (by decide +kernel)) (Block.ok.part holds9_22 0 1860 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_20 3783 214) (Block.part data9_21 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 3783 214 (by decide +kernel)) (Block.ok.part holds9_21 0 2822 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_20 674 3109)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_20 674 3109 (by decide +kernel))
