module

public import PeakReview.Proofs.Edge16S089S000.Part00008
public import PeakReview.Proofs.Edge16S089S001.Part00009
public import PeakReview.Proofs.Edge16S089S002.Part00011
public import PeakReview.Proofs.Edge16S089S003.Part00011
public import PeakReview.Proofs.Edge16S089S004.Part00012
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S089.Data

/-! Terminal root 16. The kernel checks every transition on 166,382 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds22_56 : Block.ok 16 data22_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_9 3843 4) Edge16S089S004.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_9 3843 4 (by decide +kernel)) Edge16S089S004.holds0_10)

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.part Edge16S089S004.data0_9 30 3813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S089S004.holds0_9 30 3813 (by decide +kernel))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_8 96 3751) (Block.part Edge16S089S004.data0_9 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_8 96 3751 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_9 0 30 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_7 152 3695) (Block.part Edge16S089S004.data0_8 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_7 152 3695 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_8 0 96 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_6 39 3808) (Block.part Edge16S089S004.data0_7 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_6 39 3808 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_7 0 152 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_4 3657 190) (Block.add Edge16S089S004.data0_5 (Block.part Edge16S089S004.data0_6 0 39)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_4 3657 190 (by decide +kernel)) (Block.ok.add Edge16S089S004.holds0_5 (Block.ok.part Edge16S089S004.holds0_6 0 39 (by decide +kernel))))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_3 3410 437) (Block.part Edge16S089S004.data0_4 0 3657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_3 3410 437 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_4 0 3657 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_2 3311 536) (Block.part Edge16S089S004.data0_3 0 3410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_2 3311 536 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_3 0 3410 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_1 3214 633) (Block.part Edge16S089S004.data0_2 0 3311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_1 3214 633 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_2 0 3311 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S004.data0_0 3289 558) (Block.part Edge16S089S004.data0_1 0 3214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S004.holds0_0 3289 558 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_1 0 3214 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_10 3423 425) (Block.part Edge16S089S004.data0_0 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_10 3423 425 (by decide +kernel)) (Block.ok.part Edge16S089S004.holds0_0 0 3289 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_9 3519 328) (Block.part Edge16S089S003.data0_10 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_9 3519 328 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_10 0 3423 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_8 3535 312) (Block.part Edge16S089S003.data0_9 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_8 3535 312 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_9 0 3519 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_7 3610 237) (Block.part Edge16S089S003.data0_8 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_7 3610 237 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_8 0 3535 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_6 3430 417) (Block.part Edge16S089S003.data0_7 0 3610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_6 3430 417 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_7 0 3610 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_5 3403 444) (Block.part Edge16S089S003.data0_6 0 3430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_5 3403 444 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_6 0 3430 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_4 3345 502) (Block.part Edge16S089S003.data0_5 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_4 3345 502 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_5 0 3403 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_3 3515 332) (Block.part Edge16S089S003.data0_4 0 3345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_3 3515 332 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_4 0 3345 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.part Edge16S089S003.data0_3 45 3470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S089S003.holds0_3 45 3470 (by decide +kernel))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_2 329 3518) (Block.part Edge16S089S003.data0_3 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_2 329 3518 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_3 0 45 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_1 473 3374) (Block.part Edge16S089S003.data0_2 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_1 473 3374 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_2 0 329 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S003.data0_0 633 3214) (Block.part Edge16S089S003.data0_1 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S003.holds0_0 633 3214 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_1 0 473 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_10 681 3167) (Block.part Edge16S089S003.data0_0 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_10 681 3167 (by decide +kernel)) (Block.ok.part Edge16S089S003.holds0_0 0 633 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_9 821 3026) (Block.part Edge16S089S002.data0_10 0 681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_9 821 3026 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_10 0 681 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_8 1153 2694) (Block.part Edge16S089S002.data0_9 0 821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_8 1153 2694 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_9 0 821 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_7 1293 2554) (Block.part Edge16S089S002.data0_8 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_7 1293 2554 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_8 0 1153 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_6 1316 2531) (Block.part Edge16S089S002.data0_7 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_6 1316 2531 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_7 0 1293 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_5 1298 2549) (Block.part Edge16S089S002.data0_6 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_5 1298 2549 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_6 0 1316 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_4 1373 2474) (Block.part Edge16S089S002.data0_5 0 1298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_4 1373 2474 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_5 0 1298 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_3 1439 2408) (Block.part Edge16S089S002.data0_4 0 1373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_3 1439 2408 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_4 0 1373 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_2 1579 2268) (Block.part Edge16S089S002.data0_3 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_2 1579 2268 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_3 0 1439 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_1 1579 2268) (Block.part Edge16S089S002.data0_2 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_1 1579 2268 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_2 0 1579 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S002.data0_0 1646 2201) (Block.part Edge16S089S002.data0_1 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S002.holds0_0 1646 2201 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_1 0 1579 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_10 1749 2099) (Block.part Edge16S089S002.data0_0 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_10 1749 2099 (by decide +kernel)) (Block.ok.part Edge16S089S002.holds0_0 0 1646 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_9 1883 1964) (Block.part Edge16S089S001.data0_10 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_9 1883 1964 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_10 0 1749 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_8 1882 1965) (Block.part Edge16S089S001.data0_9 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_8 1882 1965 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_9 0 1883 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_7 1965 1882) (Block.part Edge16S089S001.data0_8 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_7 1965 1882 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_8 0 1882 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_6 2094 1753) (Block.part Edge16S089S001.data0_7 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_6 2094 1753 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_7 0 1965 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_5 2274 1573) (Block.part Edge16S089S001.data0_6 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_5 2274 1573 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_6 0 2094 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_4 2623 1224) (Block.part Edge16S089S001.data0_5 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_4 2623 1224 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_5 0 2274 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_3 2893 954) (Block.part Edge16S089S001.data0_4 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_3 2893 954 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_4 0 2623 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_2 3097 750) (Block.part Edge16S089S001.data0_3 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_2 3097 750 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_3 0 2893 (by decide +kernel)))
