module

public import PeakReview.Proofs.Edge20S015.Part00061

/-! Terminal root 20. The kernel checks every transition on 166,970 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_26 : Block.ok 20 data13_26 :=
  Block.pass (b := (Block.add (Block.part data14_34 383 3589) (Block.part data14_35 0 1482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_34 383 3589 (by decide +kernel)) (Block.ok.part holds14_35 0 1482 (by decide +kernel)))

theorem holds13_25 : Block.ok 20 data13_25 :=
  Block.pass (b := (Block.add (Block.part data14_32 3180 792) (Block.add data14_33 (Block.part data14_34 0 383)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_32 3180 792 (by decide +kernel)) (Block.ok.add holds14_33 (Block.ok.part holds14_34 0 383 (by decide +kernel))))

theorem holds13_24 : Block.ok 20 data13_24 :=
  Block.pass (b := (Block.add (Block.part data14_31 1816 2155) (Block.part data14_32 0 3180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_31 1816 2155 (by decide +kernel)) (Block.ok.part holds14_32 0 3180 (by decide +kernel)))

theorem holds13_23 : Block.ok 20 data13_23 :=
  Block.pass (b := (Block.add (Block.part data14_30 445 3527) (Block.part data14_31 0 1816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_30 445 3527 (by decide +kernel)) (Block.ok.part holds14_31 0 1816 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_28 3152 820) (Block.add data14_29 (Block.part data14_30 0 445)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_28 3152 820 (by decide +kernel)) (Block.ok.add holds14_29 (Block.ok.part holds14_30 0 445 (by decide +kernel))))

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_27 1994 1977) (Block.part data14_28 0 3152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 1994 1977 (by decide +kernel)) (Block.ok.part holds14_28 0 3152 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_26 895 3077) (Block.part data14_27 0 1994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 895 3077 (by decide +kernel)) (Block.ok.part holds14_27 0 1994 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_24 3849 123) (Block.add data14_25 (Block.part data14_26 0 895)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 3849 123 (by decide +kernel)) (Block.ok.add holds14_25 (Block.ok.part holds14_26 0 895 (by decide +kernel))))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_23 2840 1131) (Block.part data14_24 0 3849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 2840 1131 (by decide +kernel)) (Block.ok.part holds14_24 0 3849 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_22 1906 2066) (Block.part data14_23 0 2840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 1906 2066 (by decide +kernel)) (Block.ok.part holds14_23 0 2840 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 830 3142) (Block.part data14_22 0 1906))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 830 3142 (by decide +kernel)) (Block.ok.part holds14_22 0 1906 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_19 3616 355) (Block.add data14_20 (Block.part data14_21 0 830)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 3616 355 (by decide +kernel)) (Block.ok.add holds14_20 (Block.ok.part holds14_21 0 830 (by decide +kernel))))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 2236 1736) (Block.part data14_19 0 3616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 2236 1736 (by decide +kernel)) (Block.ok.part holds14_19 0 3616 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 899 3073) (Block.part data14_18 0 2236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 899 3073 (by decide +kernel)) (Block.ok.part holds14_18 0 2236 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_15 3667 304) (Block.add data14_16 (Block.part data14_17 0 899)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 3667 304 (by decide +kernel)) (Block.ok.add holds14_16 (Block.ok.part holds14_17 0 899 (by decide +kernel))))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 2347 1625) (Block.part data14_15 0 3667))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 2347 1625 (by decide +kernel)) (Block.ok.part holds14_15 0 3667 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1121 2851) (Block.part data14_14 0 2347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1121 2851 (by decide +kernel)) (Block.ok.part holds14_14 0 2347 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 3925 46) (Block.add data14_12 (Block.part data14_13 0 1121)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 3925 46 (by decide +kernel)) (Block.ok.add holds14_12 (Block.ok.part holds14_13 0 1121 (by decide +kernel))))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 2677 1295) (Block.part data14_11 0 3925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 2677 1295 (by decide +kernel)) (Block.ok.part holds14_11 0 3925 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1385 2587) (Block.part data14_10 0 2677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1385 2587 (by decide +kernel)) (Block.ok.part holds14_10 0 2677 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 3910 61) (Block.add data14_8 (Block.part data14_9 0 1385)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3910 61 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 1385 (by decide +kernel))))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2587 1385) (Block.part data14_7 0 3910))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2587 1385 (by decide +kernel)) (Block.ok.part holds14_7 0 3910 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1253 2719) (Block.part data14_6 0 2587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1253 2719 (by decide +kernel)) (Block.ok.part holds14_6 0 2587 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3920 51) (Block.add data14_4 (Block.part data14_5 0 1253)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3920 51 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 1253 (by decide +kernel))))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2607 1365) (Block.part data14_3 0 3920))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2607 1365 (by decide +kernel)) (Block.ok.part holds14_3 0 3920 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1149 2823) (Block.part data14_2 0 2607))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1149 2823 (by decide +kernel)) (Block.ok.part holds14_2 0 2607 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1149 (by decide +kernel)))

theorem holds12_24 : Block.ok 20 data12_24 :=
  Block.pass (b := (Block.add (Block.part data13_28 3801 220) data13_29)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_28 3801 220 (by decide +kernel)) holds13_29)

theorem holds12_23 : Block.ok 20 data12_23 :=
  Block.pass (b := (Block.add (Block.part data13_27 3530 491) (Block.part data13_28 0 3801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_27 3530 491 (by decide +kernel)) (Block.ok.part holds13_28 0 3801 (by decide +kernel)))

theorem holds12_22 : Block.ok 20 data12_22 :=
  Block.pass (b := (Block.add (Block.part data13_26 3024 997) (Block.part data13_27 0 3530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_26 3024 997 (by decide +kernel)) (Block.ok.part holds13_27 0 3530 (by decide +kernel)))

theorem holds12_21 : Block.ok 20 data12_21 :=
  Block.pass (b := (Block.add (Block.part data13_25 2434 1586) (Block.part data13_26 0 3024))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_25 2434 1586 (by decide +kernel)) (Block.ok.part holds13_26 0 3024 (by decide +kernel)))

theorem holds12_20 : Block.ok 20 data12_20 :=
  Block.pass (b := (Block.add (Block.part data13_24 1810 2211) (Block.part data13_25 0 2434))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_24 1810 2211 (by decide +kernel)) (Block.ok.part holds13_25 0 2434 (by decide +kernel)))

theorem holds12_19 : Block.ok 20 data12_19 :=
  Block.pass (b := (Block.add (Block.part data13_23 1072 2949) (Block.part data13_24 0 1810))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_23 1072 2949 (by decide +kernel)) (Block.ok.part holds13_24 0 1810 (by decide +kernel)))

theorem holds12_18 : Block.ok 20 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_22 292 3729) (Block.part data13_23 0 1072))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_22 292 3729 (by decide +kernel)) (Block.ok.part holds13_23 0 1072 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_20 3443 578) (Block.add data13_21 (Block.part data13_22 0 292)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 3443 578 (by decide +kernel)) (Block.ok.add holds13_21 (Block.ok.part holds13_22 0 292 (by decide +kernel))))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_19 2733 1288) (Block.part data13_20 0 3443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 2733 1288 (by decide +kernel)) (Block.ok.part holds13_20 0 3443 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_18 2017 2004) (Block.part data13_19 0 2733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 2017 2004 (by decide +kernel)) (Block.ok.part holds13_19 0 2733 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_17 1324 2696) (Block.part data13_18 0 2017))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 1324 2696 (by decide +kernel)) (Block.ok.part holds13_18 0 2017 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 632 3389) (Block.part data13_17 0 1324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 632 3389 (by decide +kernel)) (Block.ok.part holds13_17 0 1324 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 3725 296) (Block.add data13_15 (Block.part data13_16 0 632)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 3725 296 (by decide +kernel)) (Block.ok.add holds13_15 (Block.ok.part holds13_16 0 632 (by decide +kernel))))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 2735 1286) (Block.part data13_14 0 3725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 2735 1286 (by decide +kernel)) (Block.ok.part holds13_14 0 3725 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 1793 2227) (Block.part data13_13 0 2735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 1793 2227 (by decide +kernel)) (Block.ok.part holds13_13 0 2735 (by decide +kernel)))
