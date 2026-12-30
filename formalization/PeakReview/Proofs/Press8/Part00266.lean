module

public import PeakReview.Proofs.Press8.Part00260

/-! Terminal root 8. The kernel checks every transition on 145,852 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_32 : Block.ok 8 data28_32 :=
  Block.pass (b := (Block.add (Block.part data29_40 2897 1188) data29_41)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_40 2897 1188 (by decide +kernel)) holds29_41)

theorem holds28_31 : Block.ok 8 data28_31 :=
  Block.pass (b := (Block.add (Block.part data29_39 1551 2534) (Block.part data29_40 0 2897))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_39 1551 2534 (by decide +kernel)) (Block.ok.part holds29_40 0 2897 (by decide +kernel)))

theorem holds28_30 : Block.ok 8 data28_30 :=
  Block.pass (b := (Block.add (Block.part data29_38 257 3828) (Block.part data29_39 0 1551))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_38 257 3828 (by decide +kernel)) (Block.ok.part holds29_39 0 1551 (by decide +kernel)))

theorem holds28_29 : Block.ok 8 data28_29 :=
  Block.pass (b := (Block.add (Block.part data29_36 3171 913) (Block.add data29_37 (Block.part data29_38 0 257)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_36 3171 913 (by decide +kernel)) (Block.ok.add holds29_37 (Block.ok.part holds29_38 0 257 (by decide +kernel))))

theorem holds28_28 : Block.ok 8 data28_28 :=
  Block.pass (b := (Block.add (Block.part data29_35 1993 2092) (Block.part data29_36 0 3171))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_35 1993 2092 (by decide +kernel)) (Block.ok.part holds29_36 0 3171 (by decide +kernel)))

theorem holds28_27 : Block.ok 8 data28_27 :=
  Block.pass (b := (Block.add (Block.part data29_34 713 3372) (Block.part data29_35 0 1993))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_34 713 3372 (by decide +kernel)) (Block.ok.part holds29_35 0 1993 (by decide +kernel)))

theorem holds28_26 : Block.ok 8 data28_26 :=
  Block.pass (b := (Block.add (Block.part data29_32 3496 589) (Block.add data29_33 (Block.part data29_34 0 713)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_32 3496 589 (by decide +kernel)) (Block.ok.add holds29_33 (Block.ok.part holds29_34 0 713 (by decide +kernel))))

theorem holds28_25 : Block.ok 8 data28_25 :=
  Block.pass (b := (Block.add (Block.part data29_31 2130 1955) (Block.part data29_32 0 3496))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_31 2130 1955 (by decide +kernel)) (Block.ok.part holds29_32 0 3496 (by decide +kernel)))

theorem holds28_24 : Block.ok 8 data28_24 :=
  Block.pass (b := (Block.add (Block.part data29_30 932 3152) (Block.part data29_31 0 2130))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_30 932 3152 (by decide +kernel)) (Block.ok.part holds29_31 0 2130 (by decide +kernel)))

theorem holds28_23 : Block.ok 8 data28_23 :=
  Block.pass (b := (Block.add (Block.part data29_28 3814 271) (Block.add data29_29 (Block.part data29_30 0 932)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_28 3814 271 (by decide +kernel)) (Block.ok.add holds29_29 (Block.ok.part holds29_30 0 932 (by decide +kernel))))

theorem holds28_22 : Block.ok 8 data28_22 :=
  Block.pass (b := (Block.add (Block.part data29_27 2688 1397) (Block.part data29_28 0 3814))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_27 2688 1397 (by decide +kernel)) (Block.ok.part holds29_28 0 3814 (by decide +kernel)))

theorem holds28_21 : Block.ok 8 data28_21 :=
  Block.pass (b := (Block.add (Block.part data29_26 1536 2549) (Block.part data29_27 0 2688))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_26 1536 2549 (by decide +kernel)) (Block.ok.part holds29_27 0 2688 (by decide +kernel)))

theorem holds28_20 : Block.ok 8 data28_20 :=
  Block.pass (b := (Block.add (Block.part data29_25 353 3732) (Block.part data29_26 0 1536))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_25 353 3732 (by decide +kernel)) (Block.ok.part holds29_26 0 1536 (by decide +kernel)))

theorem holds28_19 : Block.ok 8 data28_19 :=
  Block.pass (b := (Block.add (Block.part data29_23 3284 801) (Block.add data29_24 (Block.part data29_25 0 353)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_23 3284 801 (by decide +kernel)) (Block.ok.add holds29_24 (Block.ok.part holds29_25 0 353 (by decide +kernel))))

theorem holds28_18 : Block.ok 8 data28_18 :=
  Block.pass (b := (Block.add (Block.part data29_22 1962 2123) (Block.part data29_23 0 3284))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_22 1962 2123 (by decide +kernel)) (Block.ok.part holds29_23 0 3284 (by decide +kernel)))

theorem holds28_17 : Block.ok 8 data28_17 :=
  Block.pass (b := (Block.add (Block.part data29_21 683 3402) (Block.part data29_22 0 1962))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_21 683 3402 (by decide +kernel)) (Block.ok.part holds29_22 0 1962 (by decide +kernel)))

theorem holds28_16 : Block.ok 8 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_19 3469 616) (Block.add data29_20 (Block.part data29_21 0 683)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_19 3469 616 (by decide +kernel)) (Block.ok.add holds29_20 (Block.ok.part holds29_21 0 683 (by decide +kernel))))

theorem holds28_15 : Block.ok 8 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_18 2282 1802) (Block.part data29_19 0 3469))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_18 2282 1802 (by decide +kernel)) (Block.ok.part holds29_19 0 3469 (by decide +kernel)))

theorem holds28_14 : Block.ok 8 data28_14 :=
  Block.pass (b := (Block.add (Block.part data29_17 1040 3045) (Block.part data29_18 0 2282))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_17 1040 3045 (by decide +kernel)) (Block.ok.part holds29_18 0 2282 (by decide +kernel)))

theorem holds28_13 : Block.ok 8 data28_13 :=
  Block.pass (b := (Block.add (Block.part data29_15 3923 162) (Block.add data29_16 (Block.part data29_17 0 1040)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_15 3923 162 (by decide +kernel)) (Block.ok.add holds29_16 (Block.ok.part holds29_17 0 1040 (by decide +kernel))))

theorem holds28_12 : Block.ok 8 data28_12 :=
  Block.pass (b := (Block.add (Block.part data29_14 2799 1286) (Block.part data29_15 0 3923))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_14 2799 1286 (by decide +kernel)) (Block.ok.part holds29_15 0 3923 (by decide +kernel)))

theorem holds28_11 : Block.ok 8 data28_11 :=
  Block.pass (b := (Block.add (Block.part data29_13 1755 2330) (Block.part data29_14 0 2799))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_13 1755 2330 (by decide +kernel)) (Block.ok.part holds29_14 0 2799 (by decide +kernel)))

theorem holds28_10 : Block.ok 8 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_12 625 3459) (Block.part data29_13 0 1755))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_12 625 3459 (by decide +kernel)) (Block.ok.part holds29_13 0 1755 (by decide +kernel)))

theorem holds28_9 : Block.ok 8 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_10 3577 508) (Block.add data29_11 (Block.part data29_12 0 625)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_10 3577 508 (by decide +kernel)) (Block.ok.add holds29_11 (Block.ok.part holds29_12 0 625 (by decide +kernel))))

theorem holds28_8 : Block.ok 8 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_9 2600 1485) (Block.part data29_10 0 3577))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_9 2600 1485 (by decide +kernel)) (Block.ok.part holds29_10 0 3577 (by decide +kernel)))

theorem holds28_7 : Block.ok 8 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_8 1591 2494) (Block.part data29_9 0 2600))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 1591 2494 (by decide +kernel)) (Block.ok.part holds29_9 0 2600 (by decide +kernel)))

theorem holds28_6 : Block.ok 8 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_7 635 3450) (Block.part data29_8 0 1591))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 635 3450 (by decide +kernel)) (Block.ok.part holds29_8 0 1591 (by decide +kernel)))

theorem holds28_5 : Block.ok 8 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_5 3896 189) (Block.add data29_6 (Block.part data29_7 0 635)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 3896 189 (by decide +kernel)) (Block.ok.add holds29_6 (Block.ok.part holds29_7 0 635 (by decide +kernel))))

theorem holds28_4 : Block.ok 8 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_4 3007 1078) (Block.part data29_5 0 3896))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 3007 1078 (by decide +kernel)) (Block.ok.part holds29_5 0 3896 (by decide +kernel)))

theorem holds28_3 : Block.ok 8 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_3 2231 1854) (Block.part data29_4 0 3007))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2231 1854 (by decide +kernel)) (Block.ok.part holds29_4 0 3007 (by decide +kernel)))

theorem holds28_2 : Block.ok 8 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_2 1398 2687) (Block.part data29_3 0 2231))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 1398 2687 (by decide +kernel)) (Block.ok.part holds29_3 0 2231 (by decide +kernel)))

theorem holds28_1 : Block.ok 8 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_1 596 3489) (Block.part data29_2 0 1398))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 596 3489 (by decide +kernel)) (Block.ok.part holds29_2 0 1398 (by decide +kernel)))

theorem holds28_0 : Block.ok 8 data28_0 :=
  Block.pass (b := (Block.add data29_0 (Block.part data29_1 0 596))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds29_0 (Block.ok.part holds29_1 0 596 (by decide +kernel)))

theorem holds27_23 : Block.ok 8 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_31 2221 1831) data28_32)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_31 2221 1831 (by decide +kernel)) holds28_32)

theorem holds27_22 : Block.ok 8 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_30 510 3542) (Block.part data28_31 0 2221))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_30 510 3542 (by decide +kernel)) (Block.ok.part holds28_31 0 2221 (by decide +kernel)))

theorem holds27_21 : Block.ok 8 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_28 2880 1171) (Block.add data28_29 (Block.part data28_30 0 510)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_28 2880 1171 (by decide +kernel)) (Block.ok.add holds28_29 (Block.ok.part holds28_30 0 510 (by decide +kernel))))
