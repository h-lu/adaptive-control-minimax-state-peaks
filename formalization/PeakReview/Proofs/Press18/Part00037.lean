module

public import PeakReview.Proofs.Press18.Part00031

/-! Terminal root 18. The kernel checks every transition on 146,058 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_21 : Block.ok 18 data28_21 :=
  Block.pass (b := (Block.add (Block.part data29_21 2277 1766) (Block.part data29_22 0 2655))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_21 2277 1766 (by decide +kernel)) (Block.ok.part holds29_22 0 2655 (by decide +kernel)))

theorem holds28_20 : Block.ok 18 data28_20 :=
  Block.pass (b := (Block.add (Block.part data29_20 1816 2227) (Block.part data29_21 0 2277))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_20 1816 2227 (by decide +kernel)) (Block.ok.part holds29_21 0 2277 (by decide +kernel)))

theorem holds28_19 : Block.ok 18 data28_19 :=
  Block.pass (b := (Block.add (Block.part data29_19 1226 2817) (Block.part data29_20 0 1816))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_19 1226 2817 (by decide +kernel)) (Block.ok.part holds29_20 0 1816 (by decide +kernel)))

theorem holds28_18 : Block.ok 18 data28_18 :=
  Block.pass (b := (Block.add (Block.part data29_18 790 3254) (Block.part data29_19 0 1226))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_18 790 3254 (by decide +kernel)) (Block.ok.part holds29_19 0 1226 (by decide +kernel)))

theorem holds28_17 : Block.ok 18 data28_17 :=
  Block.pass (b := (Block.add (Block.part data29_17 187 3856) (Block.part data29_18 0 790))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_17 187 3856 (by decide +kernel)) (Block.ok.part holds29_18 0 790 (by decide +kernel)))

theorem holds28_16 : Block.ok 18 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_15 3702 341) (Block.add data29_16 (Block.part data29_17 0 187)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_15 3702 341 (by decide +kernel)) (Block.ok.add holds29_16 (Block.ok.part holds29_17 0 187 (by decide +kernel))))

theorem holds28_15 : Block.ok 18 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_14 3154 889) (Block.part data29_15 0 3702))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_14 3154 889 (by decide +kernel)) (Block.ok.part holds29_15 0 3702 (by decide +kernel)))

theorem holds28_14 : Block.ok 18 data28_14 :=
  Block.pass (b := (Block.add (Block.part data29_13 2580 1464) (Block.part data29_14 0 3154))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_13 2580 1464 (by decide +kernel)) (Block.ok.part holds29_14 0 3154 (by decide +kernel)))

theorem holds28_13 : Block.ok 18 data28_13 :=
  Block.pass (b := (Block.add (Block.part data29_12 2047 1996) (Block.part data29_13 0 2580))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_12 2047 1996 (by decide +kernel)) (Block.ok.part holds29_13 0 2580 (by decide +kernel)))

theorem holds28_12 : Block.ok 18 data28_12 :=
  Block.pass (b := (Block.add (Block.part data29_11 1799 2244) (Block.part data29_12 0 2047))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_11 1799 2244 (by decide +kernel)) (Block.ok.part holds29_12 0 2047 (by decide +kernel)))

theorem holds28_11 : Block.ok 18 data28_11 :=
  Block.pass (b := (Block.add (Block.part data29_10 1460 2583) (Block.part data29_11 0 1799))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_10 1460 2583 (by decide +kernel)) (Block.ok.part holds29_11 0 1799 (by decide +kernel)))

theorem holds28_10 : Block.ok 18 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_9 1335 2709) (Block.part data29_10 0 1460))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_9 1335 2709 (by decide +kernel)) (Block.ok.part holds29_10 0 1460 (by decide +kernel)))

theorem holds28_9 : Block.ok 18 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_8 1276 2767) (Block.part data29_9 0 1335))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 1276 2767 (by decide +kernel)) (Block.ok.part holds29_9 0 1335 (by decide +kernel)))

theorem holds28_8 : Block.ok 18 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_7 1241 2802) (Block.part data29_8 0 1276))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 1241 2802 (by decide +kernel)) (Block.ok.part holds29_8 0 1276 (by decide +kernel)))

theorem holds28_7 : Block.ok 18 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_6 1278 2765) (Block.part data29_7 0 1241))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 1278 2765 (by decide +kernel)) (Block.ok.part holds29_7 0 1241 (by decide +kernel)))

theorem holds28_6 : Block.ok 18 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_5 1467 2576) (Block.part data29_6 0 1278))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 1467 2576 (by decide +kernel)) (Block.ok.part holds29_6 0 1278 (by decide +kernel)))

theorem holds28_5 : Block.ok 18 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_4 1426 2618) (Block.part data29_5 0 1467))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 1426 2618 (by decide +kernel)) (Block.ok.part holds29_5 0 1467 (by decide +kernel)))

theorem holds28_4 : Block.ok 18 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_3 1759 2284) (Block.part data29_4 0 1426))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 1759 2284 (by decide +kernel)) (Block.ok.part holds29_4 0 1426 (by decide +kernel)))

theorem holds28_3 : Block.ok 18 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_2 2184 1859) (Block.part data29_3 0 1759))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 2184 1859 (by decide +kernel)) (Block.ok.part holds29_3 0 1759 (by decide +kernel)))

theorem holds28_2 : Block.ok 18 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 2560 1483) (Block.part data29_2 0 2184))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2560 1483 (by decide +kernel)) (Block.ok.part holds29_2 0 2184 (by decide +kernel)))

theorem holds28_1 : Block.ok 18 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 3084 959) (Block.part data29_1 0 2560))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 3084 959 (by decide +kernel)) (Block.ok.part holds29_1 0 2560 (by decide +kernel)))

theorem holds28_0 : Block.ok 18 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 3084)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 3084 (by decide +kernel))

theorem holds27_26 : Block.ok 18 data27_26 :=
  Block.pass (b := (Block.add (Block.part data28_29 3760 301) data28_30)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_29 3760 301 (by decide +kernel)) holds28_30)

theorem holds27_25 : Block.ok 18 data27_25 :=
  Block.pass (b := (Block.add (Block.part data28_28 3106 955) (Block.part data28_29 0 3760))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_28 3106 955 (by decide +kernel)) (Block.ok.part holds28_29 0 3760 (by decide +kernel)))

theorem holds27_24 : Block.ok 18 data27_24 :=
  Block.pass (b := (Block.add (Block.part data28_27 2344 1717) (Block.part data28_28 0 3106))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 2344 1717 (by decide +kernel)) (Block.ok.part holds28_28 0 3106 (by decide +kernel)))

theorem holds27_23 : Block.ok 18 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_26 1623 2438) (Block.part data28_27 0 2344))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_26 1623 2438 (by decide +kernel)) (Block.ok.part holds28_27 0 2344 (by decide +kernel)))

theorem holds27_22 : Block.ok 18 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_25 972 3089) (Block.part data28_26 0 1623))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_25 972 3089 (by decide +kernel)) (Block.ok.part holds28_26 0 1623 (by decide +kernel)))

theorem holds27_21 : Block.ok 18 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_24 134 3927) (Block.part data28_25 0 972))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 134 3927 (by decide +kernel)) (Block.ok.part holds28_25 0 972 (by decide +kernel)))

theorem holds27_20 : Block.ok 18 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_22 3218 843) (Block.add data28_23 (Block.part data28_24 0 134)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_22 3218 843 (by decide +kernel)) (Block.ok.add holds28_23 (Block.ok.part holds28_24 0 134 (by decide +kernel))))

theorem holds27_19 : Block.ok 18 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_21 2259 1802) (Block.part data28_22 0 3218))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_21 2259 1802 (by decide +kernel)) (Block.ok.part holds28_22 0 3218 (by decide +kernel)))

theorem holds27_18 : Block.ok 18 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_20 1356 2705) (Block.part data28_21 0 2259))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 1356 2705 (by decide +kernel)) (Block.ok.part holds28_21 0 2259 (by decide +kernel)))

theorem holds27_17 : Block.ok 18 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_19 400 3661) (Block.part data28_20 0 1356))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_19 400 3661 (by decide +kernel)) (Block.ok.part holds28_20 0 1356 (by decide +kernel)))

theorem holds27_16 : Block.ok 18 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_17 3455 606) (Block.add data28_18 (Block.part data28_19 0 400)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 3455 606 (by decide +kernel)) (Block.ok.add holds28_18 (Block.ok.part holds28_19 0 400 (by decide +kernel))))

theorem holds27_15 : Block.ok 18 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_16 2579 1482) (Block.part data28_17 0 3455))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 2579 1482 (by decide +kernel)) (Block.ok.part holds28_17 0 3455 (by decide +kernel)))

theorem holds27_14 : Block.ok 18 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_15 1635 2427) (Block.part data28_16 0 2579))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_15 1635 2427 (by decide +kernel)) (Block.ok.part holds28_16 0 2579 (by decide +kernel)))

theorem holds27_13 : Block.ok 18 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_14 799 3262) (Block.part data28_15 0 1635))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 799 3262 (by decide +kernel)) (Block.ok.part holds28_15 0 1635 (by decide +kernel)))
