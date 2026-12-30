module

public import PeakReview.Proofs.Edge16S048S000.Part00003
public import PeakReview.Proofs.Edge16S048S001.Part00003
public import PeakReview.Proofs.Edge16S048S002.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S048.Data

/-! Terminal root 16. The kernel checks every transition on 166,669 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds28_38 : Block.ok 16 data28_38 :=
  Block.pass (b := (Block.part Edge16S048S002.data0_11 2667 1089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S048S002.holds0_11 2667 1089 (by decide +kernel))

theorem holds28_37 : Block.ok 16 data28_37 :=
  Block.pass (b := (Block.part Edge16S048S002.data0_11 1901 766)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S048S002.holds0_11 1901 766 (by decide +kernel))

theorem holds28_36 : Block.ok 16 data28_36 :=
  Block.pass (b := (Block.part Edge16S048S002.data0_11 1348 553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S048S002.holds0_11 1348 553 (by decide +kernel))

theorem holds28_35 : Block.ok 16 data28_35 :=
  Block.pass (b := (Block.part Edge16S048S002.data0_11 399 949)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S048S002.holds0_11 399 949 (by decide +kernel))

theorem holds28_34 : Block.ok 16 data28_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_10 2718 1038) (Block.part Edge16S048S002.data0_11 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_10 2718 1038 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_11 0 399 (by decide +kernel)))

theorem holds28_33 : Block.ok 16 data28_33 :=
  Block.pass (b := (Block.part Edge16S048S002.data0_10 1391 1327)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S048S002.holds0_10 1391 1327 (by decide +kernel))

theorem holds28_32 : Block.ok 16 data28_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_9 3242 514) (Block.part Edge16S048S002.data0_10 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_9 3242 514 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_10 0 1391 (by decide +kernel)))

theorem holds28_31 : Block.ok 16 data28_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_8 3635 120) (Block.part Edge16S048S002.data0_9 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_8 3635 120 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_9 0 3242 (by decide +kernel)))

theorem holds28_30 : Block.ok 16 data28_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_7 3542 214) (Block.part Edge16S048S002.data0_8 0 3635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_7 3542 214 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_8 0 3635 (by decide +kernel)))

theorem holds28_29 : Block.ok 16 data28_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_6 3284 472) (Block.part Edge16S048S002.data0_7 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_6 3284 472 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_7 0 3542 (by decide +kernel)))

theorem holds28_28 : Block.ok 16 data28_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_5 3003 753) (Block.part Edge16S048S002.data0_6 0 3284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_5 3003 753 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_6 0 3284 (by decide +kernel)))

theorem holds28_27 : Block.ok 16 data28_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_4 2608 1147) (Block.part Edge16S048S002.data0_5 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_4 2608 1147 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_5 0 3003 (by decide +kernel)))

theorem holds28_26 : Block.ok 16 data28_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_3 2398 1358) (Block.part Edge16S048S002.data0_4 0 2608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_3 2398 1358 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_4 0 2608 (by decide +kernel)))

theorem holds28_25 : Block.ok 16 data28_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_2 2081 1675) (Block.part Edge16S048S002.data0_3 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_2 2081 1675 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_3 0 2398 (by decide +kernel)))

theorem holds28_24 : Block.ok 16 data28_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_1 1769 1987) (Block.part Edge16S048S002.data0_2 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_1 1769 1987 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_2 0 2081 (by decide +kernel)))

theorem holds28_23 : Block.ok 16 data28_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S002.data0_0 1381 2374) (Block.part Edge16S048S002.data0_1 0 1769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S002.holds0_0 1381 2374 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_1 0 1769 (by decide +kernel)))

theorem holds28_22 : Block.ok 16 data28_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_11 984 2772) (Block.part Edge16S048S002.data0_0 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_11 984 2772 (by decide +kernel)) (Block.ok.part Edge16S048S002.holds0_0 0 1381 (by decide +kernel)))

theorem holds28_21 : Block.ok 16 data28_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_10 578 3178) (Block.part Edge16S048S001.data0_11 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_10 578 3178 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_11 0 984 (by decide +kernel)))

theorem holds28_20 : Block.ok 16 data28_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_9 259 3496) (Block.part Edge16S048S001.data0_10 0 578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_9 259 3496 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_10 0 578 (by decide +kernel)))

theorem holds28_19 : Block.ok 16 data28_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_8 38 3718) (Block.part Edge16S048S001.data0_9 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_8 38 3718 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_9 0 259 (by decide +kernel)))

theorem holds28_18 : Block.ok 16 data28_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_6 3600 155) (Block.add Edge16S048S001.data0_7 (Block.part Edge16S048S001.data0_8 0 38)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_6 3600 155 (by decide +kernel)) (Block.ok.add Edge16S048S001.holds0_7 (Block.ok.part Edge16S048S001.holds0_8 0 38 (by decide +kernel))))

theorem holds28_17 : Block.ok 16 data28_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_5 3444 312) (Block.part Edge16S048S001.data0_6 0 3600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_5 3444 312 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_6 0 3600 (by decide +kernel)))

theorem holds28_16 : Block.ok 16 data28_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_4 3321 435) (Block.part Edge16S048S001.data0_5 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_4 3321 435 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_5 0 3444 (by decide +kernel)))

theorem holds28_15 : Block.ok 16 data28_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_3 3220 535) (Block.part Edge16S048S001.data0_4 0 3321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_3 3220 535 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_4 0 3321 (by decide +kernel)))

theorem holds28_14 : Block.ok 16 data28_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_2 3112 644) (Block.part Edge16S048S001.data0_3 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_2 3112 644 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_3 0 3220 (by decide +kernel)))

theorem holds28_13 : Block.ok 16 data28_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_1 2930 826) (Block.part Edge16S048S001.data0_2 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_1 2930 826 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_2 0 3112 (by decide +kernel)))

theorem holds28_12 : Block.ok 16 data28_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S001.data0_0 2684 1071) (Block.part Edge16S048S001.data0_1 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S001.holds0_0 2684 1071 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_1 0 2930 (by decide +kernel)))

theorem holds28_11 : Block.ok 16 data28_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_11 2464 1292) (Block.part Edge16S048S001.data0_0 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_11 2464 1292 (by decide +kernel)) (Block.ok.part Edge16S048S001.holds0_0 0 2684 (by decide +kernel)))

theorem holds28_10 : Block.ok 16 data28_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_10 2123 1633) (Block.part Edge16S048S000.data0_11 0 2464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_10 2123 1633 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_11 0 2464 (by decide +kernel)))

theorem holds28_9 : Block.ok 16 data28_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_9 1850 1905) (Block.part Edge16S048S000.data0_10 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_9 1850 1905 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_10 0 2123 (by decide +kernel)))

theorem holds28_8 : Block.ok 16 data28_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_8 1556 2200) (Block.part Edge16S048S000.data0_9 0 1850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_8 1556 2200 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_9 0 1850 (by decide +kernel)))

theorem holds28_7 : Block.ok 16 data28_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_7 1283 2473) (Block.part Edge16S048S000.data0_8 0 1556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_7 1283 2473 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_8 0 1556 (by decide +kernel)))

theorem holds28_6 : Block.ok 16 data28_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_6 1039 2716) (Block.part Edge16S048S000.data0_7 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_6 1039 2716 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_7 0 1283 (by decide +kernel)))

theorem holds28_5 : Block.ok 16 data28_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_5 866 2890) (Block.part Edge16S048S000.data0_6 0 1039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_5 866 2890 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_6 0 1039 (by decide +kernel)))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_4 705 3051) (Block.part Edge16S048S000.data0_5 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_4 705 3051 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_5 0 866 (by decide +kernel)))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_3 662 3093) (Block.part Edge16S048S000.data0_4 0 705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_3 662 3093 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_4 0 705 (by decide +kernel)))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_2 523 3233) (Block.part Edge16S048S000.data0_3 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_2 523 3233 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_3 0 662 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S048S000.data0_1 285 3471) (Block.part Edge16S048S000.data0_2 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S048S000.holds0_1 285 3471 (by decide +kernel)) (Block.ok.part Edge16S048S000.holds0_2 0 523 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.add Edge16S048S000.data0_0 (Block.part Edge16S048S000.data0_1 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S048S000.holds0_0 (Block.ok.part Edge16S048S000.holds0_1 0 285 (by decide +kernel)))

theorem holds27_40 : Block.ok 16 data27_40 :=
  Block.pass (b := (Block.part data28_38 2447 1523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_38 2447 1523 (by decide +kernel))

theorem holds27_39 : Block.ok 16 data27_39 :=
  Block.pass (b := (Block.part data28_38 1210 1237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_38 1210 1237 (by decide +kernel))

theorem holds27_38 : Block.ok 16 data27_38 :=
  Block.pass (b := (Block.add (Block.part data28_37 3745 224) (Block.part data28_38 0 1210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_37 3745 224 (by decide +kernel)) (Block.ok.part holds28_38 0 1210 (by decide +kernel)))
