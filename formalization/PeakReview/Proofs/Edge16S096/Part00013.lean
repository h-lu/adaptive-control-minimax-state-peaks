module

public import PeakReview.Proofs.Edge16S096.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,306 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_2 569 3435) (Block.part Edge16S096S001.data0_3 0 670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_2 569 3435 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_3 0 670 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_1 570 3433) (Block.part Edge16S096S001.data0_2 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_1 570 3433 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_2 0 569 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S001.data0_0 702 3301) (Block.part Edge16S096S001.data0_1 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S001.holds0_0 702 3301 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_1 0 570 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_10 1147 2857) (Block.part Edge16S096S001.data0_0 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_10 1147 2857 (by decide +kernel)) (Block.ok.part Edge16S096S001.holds0_0 0 702 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_9 1665 2338) (Block.part Edge16S096S000.data0_10 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_9 1665 2338 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_10 0 1147 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_8 2237 1767) (Block.part Edge16S096S000.data0_9 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_8 2237 1767 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_9 0 1665 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_7 3020 983) (Block.part Edge16S096S000.data0_8 0 2237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_7 3020 983 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_8 0 2237 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_6 3749 254) (Block.part Edge16S096S000.data0_7 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_6 3749 254 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_7 0 3020 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.part Edge16S096S000.data0_6 329 3420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S096S000.holds0_6 329 3420 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_5 980 3024) (Block.part Edge16S096S000.data0_6 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_5 980 3024 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_6 0 329 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_4 1815 2188) (Block.part Edge16S096S000.data0_5 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_4 1815 2188 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_5 0 980 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_3 2704 1299) (Block.part Edge16S096S000.data0_4 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_3 2704 1299 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_4 0 1815 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_2 3481 523) (Block.part Edge16S096S000.data0_3 0 2704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_2 3481 523 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_3 0 2704 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.part Edge16S096S000.data0_2 614 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S096S000.holds0_2 614 2867 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_1 1623 2380) (Block.part Edge16S096S000.data0_2 0 614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_1 1623 2380 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_2 0 614 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S096S000.data0_0 2518 1485) (Block.part Edge16S096S000.data0_1 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S096S000.holds0_0 2518 1485 (by decide +kernel)) (Block.ok.part Edge16S096S000.holds0_1 0 1623 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part Edge16S096S000.data0_0 0 2518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S096S000.holds0_0 0 2518 (by decide +kernel))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part data23_57 3279 737) data23_58)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_57 3279 737 (by decide +kernel)) holds23_58)

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part data23_56 2382 1634) (Block.part data23_57 0 3279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_56 2382 1634 (by decide +kernel)) (Block.ok.part holds23_57 0 3279 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part data23_55 1532 2483) (Block.part data23_56 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_55 1532 2483 (by decide +kernel)) (Block.ok.part holds23_56 0 2382 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_54 693 3323) (Block.part data23_55 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_54 693 3323 (by decide +kernel)) (Block.ok.part holds23_55 0 1532 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_52 3877 138) (Block.add data23_53 (Block.part data23_54 0 693)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 3877 138 (by decide +kernel)) (Block.ok.add holds23_53 (Block.ok.part holds23_54 0 693 (by decide +kernel))))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_51 3031 985) (Block.part data23_52 0 3877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 3031 985 (by decide +kernel)) (Block.ok.part holds23_52 0 3877 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_50 2123 1893) (Block.part data23_51 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 2123 1893 (by decide +kernel)) (Block.ok.part holds23_51 0 3031 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_49 1386 2629) (Block.part data23_50 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 1386 2629 (by decide +kernel)) (Block.ok.part holds23_50 0 2123 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_48 814 3202) (Block.part data23_49 0 1386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 814 3202 (by decide +kernel)) (Block.ok.part holds23_49 0 1386 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_47 272 3744) (Block.part data23_48 0 814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 272 3744 (by decide +kernel)) (Block.ok.part holds23_48 0 814 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_45 3569 447) (Block.add data23_46 (Block.part data23_47 0 272)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 3569 447 (by decide +kernel)) (Block.ok.add holds23_46 (Block.ok.part holds23_47 0 272 (by decide +kernel))))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_44 2943 1073) (Block.part data23_45 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 2943 1073 (by decide +kernel)) (Block.ok.part holds23_45 0 3569 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_43 2252 1763) (Block.part data23_44 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 2252 1763 (by decide +kernel)) (Block.ok.part holds23_44 0 2943 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_42 1587 2429) (Block.part data23_43 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 1587 2429 (by decide +kernel)) (Block.ok.part holds23_43 0 2252 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_41 978 3038) (Block.part data23_42 0 1587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 978 3038 (by decide +kernel)) (Block.ok.part holds23_42 0 1587 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_40 348 3667) (Block.part data23_41 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 348 3667 (by decide +kernel)) (Block.ok.part holds23_41 0 978 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_38 3715 301) (Block.add data23_39 (Block.part data23_40 0 348)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 3715 301 (by decide +kernel)) (Block.ok.add holds23_39 (Block.ok.part holds23_40 0 348 (by decide +kernel))))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_37 3065 950) (Block.part data23_38 0 3715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 3065 950 (by decide +kernel)) (Block.ok.part holds23_38 0 3715 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_36 2377 1639) (Block.part data23_37 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 2377 1639 (by decide +kernel)) (Block.ok.part holds23_37 0 3065 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_35 1696 2320) (Block.part data23_36 0 2377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 1696 2320 (by decide +kernel)) (Block.ok.part holds23_36 0 2377 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_34 1120 2895) (Block.part data23_35 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 1120 2895 (by decide +kernel)) (Block.ok.part holds23_35 0 1696 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_33 456 3560) (Block.part data23_34 0 1120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 456 3560 (by decide +kernel)) (Block.ok.part holds23_34 0 1120 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_31 3907 108) (Block.add data23_32 (Block.part data23_33 0 456)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3907 108 (by decide +kernel)) (Block.ok.add holds23_32 (Block.ok.part holds23_33 0 456 (by decide +kernel))))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_30 3509 507) (Block.part data23_31 0 3907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 3509 507 (by decide +kernel)) (Block.ok.part holds23_31 0 3907 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_29 3115 901) (Block.part data23_30 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 3115 901 (by decide +kernel)) (Block.ok.part holds23_30 0 3509 (by decide +kernel)))
