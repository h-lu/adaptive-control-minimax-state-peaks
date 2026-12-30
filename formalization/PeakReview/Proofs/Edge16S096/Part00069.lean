module

public import PeakReview.Proofs.Edge16S096.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,243 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 3759 238) (Block.add data18_8 (Block.part data18_9 0 390)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3759 238 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 390 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3089 907) (Block.part data18_7 0 3759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3089 907 (by decide +kernel)) (Block.ok.part holds18_7 0 3759 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2491 1505) (Block.part data18_6 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2491 1505 (by decide +kernel)) (Block.ok.part holds18_6 0 3089 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 1991 2005) (Block.part data18_5 0 2491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1991 2005 (by decide +kernel)) (Block.ok.part holds18_5 0 2491 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1534 2463) (Block.part data18_4 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1534 2463 (by decide +kernel)) (Block.ok.part holds18_4 0 1991 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 977 3019) (Block.part data18_3 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 977 3019 (by decide +kernel)) (Block.ok.part holds18_3 0 1534 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 516 3480) (Block.part data18_2 0 977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 516 3480 (by decide +kernel)) (Block.ok.part holds18_2 0 977 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 516 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_40 2843 1144) data17_41)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 2843 1144 (by decide +kernel)) holds17_41)

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_39 1668 2318) (Block.part data17_40 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 1668 2318 (by decide +kernel)) (Block.ok.part holds17_40 0 2843 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_38 530 3457) (Block.part data17_39 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 530 3457 (by decide +kernel)) (Block.ok.part holds17_39 0 1668 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_36 3431 555) (Block.add data17_37 (Block.part data17_38 0 530)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3431 555 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 530 (by decide +kernel))))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_35 2277 1710) (Block.part data17_36 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 2277 1710 (by decide +kernel)) (Block.ok.part holds17_36 0 3431 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_34 1120 2867) (Block.part data17_35 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1120 2867 (by decide +kernel)) (Block.ok.part holds17_35 0 2277 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 3744 243) (Block.add data17_33 (Block.part data17_34 0 1120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3744 243 (by decide +kernel)) (Block.ok.add holds17_33 (Block.ok.part holds17_34 0 1120 (by decide +kernel))))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 2226 1761) (Block.part data17_32 0 3744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2226 1761 (by decide +kernel)) (Block.ok.part holds17_32 0 3744 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 785 3201) (Block.part data17_31 0 2226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 785 3201 (by decide +kernel)) (Block.ok.part holds17_31 0 2226 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 3418 568) (Block.add data17_29 (Block.part data17_30 0 785)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3418 568 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 785 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 1983 2004) (Block.part data17_28 0 3418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1983 2004 (by decide +kernel)) (Block.ok.part holds17_28 0 3418 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 430 3557) (Block.part data17_27 0 1983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 430 3557 (by decide +kernel)) (Block.ok.part holds17_27 0 1983 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2937 1050) (Block.add data17_25 (Block.part data17_26 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2937 1050 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 430 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 1473 2514) (Block.part data17_24 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1473 2514 (by decide +kernel)) (Block.ok.part holds17_24 0 2937 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 25 3961) (Block.part data17_23 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 25 3961 (by decide +kernel)) (Block.ok.part holds17_23 0 1473 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 2633 1354) (Block.add data17_21 (Block.part data17_22 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2633 1354 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 25 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 1138 2848) (Block.part data17_20 0 2633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1138 2848 (by decide +kernel)) (Block.ok.part holds17_20 0 2633 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 3762 225) (Block.add data17_18 (Block.part data17_19 0 1138)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3762 225 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 1138 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 2537 1449) (Block.part data17_17 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2537 1449 (by decide +kernel)) (Block.ok.part holds17_17 0 3762 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1146 2841) (Block.part data17_16 0 2537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1146 2841 (by decide +kernel)) (Block.ok.part holds17_16 0 2537 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 3711 276) (Block.add data17_14 (Block.part data17_15 0 1146)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3711 276 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 1146 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 2332 1655) (Block.part data17_13 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2332 1655 (by decide +kernel)) (Block.ok.part holds17_13 0 3711 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 1094 2892) (Block.part data17_12 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1094 2892 (by decide +kernel)) (Block.ok.part holds17_12 0 2332 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3878 109) (Block.add data17_10 (Block.part data17_11 0 1094)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3878 109 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 1094 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2782 1204) (Block.part data17_9 0 3878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2782 1204 (by decide +kernel)) (Block.ok.part holds17_9 0 3878 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1612 2375) (Block.part data17_8 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1612 2375 (by decide +kernel)) (Block.ok.part holds17_8 0 2782 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 556 3431) (Block.part data17_7 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 556 3431 (by decide +kernel)) (Block.ok.part holds17_7 0 1612 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3531 456) (Block.add data17_5 (Block.part data17_6 0 556)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3531 456 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 556 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2588 1399) (Block.part data17_4 0 3531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2588 1399 (by decide +kernel)) (Block.ok.part holds17_4 0 3531 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1788 2198) (Block.part data17_3 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1788 2198 (by decide +kernel)) (Block.ok.part holds17_3 0 2588 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 884 3103) (Block.part data17_2 0 1788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 884 3103 (by decide +kernel)) (Block.ok.part holds17_2 0 1788 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 884 (by decide +kernel)))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_30 2743 1272) data16_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 2743 1272 (by decide +kernel)) holds16_31)

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_29 1357 2658) (Block.part data16_30 0 2743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1357 2658 (by decide +kernel)) (Block.ok.part holds16_30 0 2743 (by decide +kernel)))
