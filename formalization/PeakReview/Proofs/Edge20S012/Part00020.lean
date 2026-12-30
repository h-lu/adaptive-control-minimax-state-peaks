module

public import PeakReview.Proofs.Edge20S012.Part00013

/-! Terminal root 20. The kernel checks every transition on 165,345 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 1926 1930) (Block.part data20_5 0 623))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1926 1930 (by decide +kernel)) (Block.ok.part holds20_5 0 623 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 3457 399) (Block.part data20_4 0 1926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3457 399 (by decide +kernel)) (Block.ok.part holds20_4 0 1926 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_3 1090 2367)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 1090 2367 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2462 1394) (Block.part data20_3 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2462 1394 (by decide +kernel)) (Block.ok.part holds20_3 0 1090 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3756 100) (Block.part data20_2 0 2462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3756 100 (by decide +kernel)) (Block.ok.part holds20_2 0 2462 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.part data20_1 1213 2543)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 1213 2543 (by decide +kernel))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2527 1329) (Block.part data20_1 0 1213))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2527 1329 (by decide +kernel)) (Block.ok.part holds20_1 0 1213 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2527)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2527 (by decide +kernel))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.part data19_31 1072 2869)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_31 1072 2869 (by decide +kernel))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_30 2030 1910) (Block.part data19_31 0 1072))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2030 1910 (by decide +kernel)) (Block.ok.part holds19_31 0 1072 (by decide +kernel)))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_29 3094 847) (Block.part data19_30 0 2030))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3094 847 (by decide +kernel)) (Block.ok.part holds19_30 0 2030 (by decide +kernel)))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.part data19_29 125 2969)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_29 125 2969 (by decide +kernel))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_28 1097 2843) (Block.part data19_29 0 125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1097 2843 (by decide +kernel)) (Block.ok.part holds19_29 0 125 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_27 2035 1905) (Block.part data19_28 0 1097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2035 1905 (by decide +kernel)) (Block.ok.part holds19_28 0 1097 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_26 2981 960) (Block.part data19_27 0 2035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2981 960 (by decide +kernel)) (Block.ok.part holds19_27 0 2035 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.part data19_26 113 2868)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_26 113 2868 (by decide +kernel))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_25 1291 2649) (Block.part data19_26 0 113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1291 2649 (by decide +kernel)) (Block.ok.part holds19_26 0 113 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_24 2347 1593) (Block.part data19_25 0 1291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2347 1593 (by decide +kernel)) (Block.ok.part holds19_25 0 1291 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_23 3213 728) (Block.part data19_24 0 2347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3213 728 (by decide +kernel)) (Block.ok.part holds19_24 0 2347 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.part data19_23 155 3058)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_23 155 3058 (by decide +kernel))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_22 946 2994) (Block.part data19_23 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 946 2994 (by decide +kernel)) (Block.ok.part holds19_23 0 155 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_21 1421 2519) (Block.part data19_22 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1421 2519 (by decide +kernel)) (Block.ok.part holds19_22 0 946 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_20 1946 1995) (Block.part data19_21 0 1421))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1946 1995 (by decide +kernel)) (Block.ok.part holds19_21 0 1421 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_19 2637 1303) (Block.part data19_20 0 1946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2637 1303 (by decide +kernel)) (Block.ok.part holds19_20 0 1946 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_18 3385 555) (Block.part data19_19 0 2637))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3385 555 (by decide +kernel)) (Block.ok.part holds19_19 0 2637 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.part data19_18 347 3038)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_18 347 3038 (by decide +kernel))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_17 1223 2718) (Block.part data19_18 0 347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1223 2718 (by decide +kernel)) (Block.ok.part holds19_18 0 347 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_16 2157 1783) (Block.part data19_17 0 1223))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2157 1783 (by decide +kernel)) (Block.ok.part holds19_17 0 1223 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_15 2909 1031) (Block.part data19_16 0 2157))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2909 1031 (by decide +kernel)) (Block.ok.part holds19_16 0 2157 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_14 3737 204) (Block.part data19_15 0 2909))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3737 204 (by decide +kernel)) (Block.ok.part holds19_15 0 2909 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.part data19_14 758 2979)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_14 758 2979 (by decide +kernel))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 1564 2376) (Block.part data19_14 0 758))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1564 2376 (by decide +kernel)) (Block.ok.part holds19_14 0 758 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 2116 1824) (Block.part data19_13 0 1564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2116 1824 (by decide +kernel)) (Block.ok.part holds19_13 0 1564 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_11 2708 1233) (Block.part data19_12 0 2116))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2708 1233 (by decide +kernel)) (Block.ok.part holds19_12 0 2116 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_10 3308 632) (Block.part data19_11 0 2708))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3308 632 (by decide +kernel)) (Block.ok.part holds19_11 0 2708 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.part data19_10 53 3255)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 53 3255 (by decide +kernel))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_9 676 3264) (Block.part data19_10 0 53))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 676 3264 (by decide +kernel)) (Block.ok.part holds19_10 0 53 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_8 1340 2601) (Block.part data19_9 0 676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1340 2601 (by decide +kernel)) (Block.ok.part holds19_9 0 676 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 2080 1860) (Block.part data19_8 0 1340))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2080 1860 (by decide +kernel)) (Block.ok.part holds19_8 0 1340 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_6 3077 863) (Block.part data19_7 0 2080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3077 863 (by decide +kernel)) (Block.ok.part holds19_7 0 2080 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.part data19_6 40 3037)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_6 40 3037 (by decide +kernel))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1090 2851) (Block.part data19_6 0 40))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1090 2851 (by decide +kernel)) (Block.ok.part holds19_6 0 40 (by decide +kernel)))
