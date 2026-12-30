module

public import PeakReview.Proofs.Edge16S089.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,196 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_1 3421 426) (Block.part Edge16S089S001.data0_2 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_1 3421 426 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_2 0 3097 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S001.data0_0 3819 28) (Block.part Edge16S089S001.data0_1 0 3421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S001.holds0_0 3819 28 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_1 0 3421 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.part Edge16S089S001.data0_0 327 3492)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S089S001.holds0_0 327 3492 (by decide +kernel))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_10 803 3044) (Block.part Edge16S089S001.data0_0 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_10 803 3044 (by decide +kernel)) (Block.ok.part Edge16S089S001.holds0_0 0 327 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_9 1096 2751) (Block.part Edge16S089S000.data0_10 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_9 1096 2751 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_10 0 803 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_8 1414 2433) (Block.part Edge16S089S000.data0_9 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_8 1414 2433 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_9 0 1096 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_7 1565 2282) (Block.part Edge16S089S000.data0_8 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_7 1565 2282 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_8 0 1414 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_6 1628 2219) (Block.part Edge16S089S000.data0_7 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_6 1628 2219 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_7 0 1565 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_5 1656 2191) (Block.part Edge16S089S000.data0_6 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_5 1656 2191 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_6 0 1628 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_4 1941 1906) (Block.part Edge16S089S000.data0_5 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_4 1941 1906 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_5 0 1656 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_3 2312 1535) (Block.part Edge16S089S000.data0_4 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_3 2312 1535 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_4 0 1941 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_2 2785 1062) (Block.part Edge16S089S000.data0_3 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_2 2785 1062 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_3 0 2312 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_1 3039 808) (Block.part Edge16S089S000.data0_2 0 2785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_1 3039 808 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_2 0 2785 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S089S000.data0_0 3392 455) (Block.part Edge16S089S000.data0_1 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S089S000.holds0_0 3392 455 (by decide +kernel)) (Block.ok.part Edge16S089S000.holds0_1 0 3039 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part Edge16S089S000.data0_0 0 3392)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S089S000.holds0_0 0 3392 (by decide +kernel))

theorem holds21_66 : Block.ok 16 data21_66 :=
  Block.pass (b := (Block.part data22_56 475 3487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_56 475 3487 (by decide +kernel))

theorem holds21_65 : Block.ok 16 data21_65 :=
  Block.pass (b := (Block.add (Block.part data22_55 806 3155) (Block.part data22_56 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_55 806 3155 (by decide +kernel)) (Block.ok.part holds22_56 0 475 (by decide +kernel)))

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.add (Block.part data22_54 1129 2833) (Block.part data22_55 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 1129 2833 (by decide +kernel)) (Block.ok.part holds22_55 0 806 (by decide +kernel)))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part data22_53 1447 2514) (Block.part data22_54 0 1129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 1447 2514 (by decide +kernel)) (Block.ok.part holds22_54 0 1129 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part data22_52 1986 1976) (Block.part data22_53 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 1986 1976 (by decide +kernel)) (Block.ok.part holds22_53 0 1447 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part data22_51 2506 1455) (Block.part data22_52 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 2506 1455 (by decide +kernel)) (Block.ok.part holds22_52 0 1986 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_50 2819 1143) (Block.part data22_51 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 2819 1143 (by decide +kernel)) (Block.ok.part holds22_51 0 2506 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part data22_49 3172 789) (Block.part data22_50 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 3172 789 (by decide +kernel)) (Block.ok.part holds22_50 0 2819 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_48 3552 410) (Block.part data22_49 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 3552 410 (by decide +kernel)) (Block.ok.part holds22_49 0 3172 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_47 3928 33) (Block.part data22_48 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 3928 33 (by decide +kernel)) (Block.ok.part holds22_48 0 3552 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.part data22_47 330 3598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_47 330 3598 (by decide +kernel))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_46 866 3096) (Block.part data22_47 0 330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 866 3096 (by decide +kernel)) (Block.ok.part holds22_47 0 330 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_45 1413 2548) (Block.part data22_46 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 1413 2548 (by decide +kernel)) (Block.ok.part holds22_46 0 866 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_44 1829 2133) (Block.part data22_45 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1829 2133 (by decide +kernel)) (Block.ok.part holds22_45 0 1413 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_43 2258 1703) (Block.part data22_44 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 2258 1703 (by decide +kernel)) (Block.ok.part holds22_44 0 1829 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_42 2732 1230) (Block.part data22_43 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 2732 1230 (by decide +kernel)) (Block.ok.part holds22_43 0 2258 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_41 3279 682) (Block.part data22_42 0 2732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 3279 682 (by decide +kernel)) (Block.ok.part holds22_42 0 2732 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_40 3833 129) (Block.part data22_41 0 3279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 3833 129 (by decide +kernel)) (Block.ok.part holds22_41 0 3279 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.part data22_40 475 3358)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_40 475 3358 (by decide +kernel))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_39 1201 2760) (Block.part data22_40 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 1201 2760 (by decide +kernel)) (Block.ok.part holds22_40 0 475 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_38 2010 1951) (Block.part data22_39 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2010 1951 (by decide +kernel)) (Block.ok.part holds22_39 0 1201 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_37 2755 1207) (Block.part data22_38 0 2010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 2755 1207 (by decide +kernel)) (Block.ok.part holds22_38 0 2010 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_36 3510 451) (Block.part data22_37 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3510 451 (by decide +kernel)) (Block.ok.part holds22_37 0 2755 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.part data22_36 236 3274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_36 236 3274 (by decide +kernel))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_35 857 3105) (Block.part data22_36 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 857 3105 (by decide +kernel)) (Block.ok.part holds22_36 0 236 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_34 1513 2448) (Block.part data22_35 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 1513 2448 (by decide +kernel)) (Block.ok.part holds22_35 0 857 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_33 2362 1600) (Block.part data22_34 0 1513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 2362 1600 (by decide +kernel)) (Block.ok.part holds22_34 0 1513 (by decide +kernel)))
