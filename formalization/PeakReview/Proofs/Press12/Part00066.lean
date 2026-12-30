module

public import PeakReview.Proofs.Press12.Part00060

/-! Terminal root 12. The kernel checks every transition on 147,344 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_82 : Block.ok 12 data38_82 :=
  Block.pass (b := (Block.add (Block.part data39_67 1987 2099) (Block.part data39_68 0 1175))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_67 1987 2099 (by decide +kernel)) (Block.ok.part holds39_68 0 1175 (by decide +kernel)))

theorem holds38_81 : Block.ok 12 data38_81 :=
  Block.pass (b := (Block.add (Block.part data39_66 2736 1350) (Block.part data39_67 0 1987))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_66 2736 1350 (by decide +kernel)) (Block.ok.part holds39_67 0 1987 (by decide +kernel)))

theorem holds38_80 : Block.ok 12 data38_80 :=
  Block.pass (b := (Block.add (Block.part data39_65 3400 685) (Block.part data39_66 0 2736))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_65 3400 685 (by decide +kernel)) (Block.ok.part holds39_66 0 2736 (by decide +kernel)))

theorem holds38_79 : Block.ok 12 data38_79 :=
  Block.pass (b := (Block.part data39_65 19 3381)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_65 19 3381 (by decide +kernel))

theorem holds38_78 : Block.ok 12 data38_78 :=
  Block.pass (b := (Block.add (Block.part data39_64 692 3394) (Block.part data39_65 0 19))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_64 692 3394 (by decide +kernel)) (Block.ok.part holds39_65 0 19 (by decide +kernel)))

theorem holds38_77 : Block.ok 12 data38_77 :=
  Block.pass (b := (Block.add (Block.part data39_63 1350 2736) (Block.part data39_64 0 692))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_63 1350 2736 (by decide +kernel)) (Block.ok.part holds39_64 0 692 (by decide +kernel)))

theorem holds38_76 : Block.ok 12 data38_76 :=
  Block.pass (b := (Block.add (Block.part data39_62 1984 2101) (Block.part data39_63 0 1350))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_62 1984 2101 (by decide +kernel)) (Block.ok.part holds39_63 0 1350 (by decide +kernel)))

theorem holds38_75 : Block.ok 12 data38_75 :=
  Block.pass (b := (Block.add (Block.part data39_61 2648 1438) (Block.part data39_62 0 1984))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_61 2648 1438 (by decide +kernel)) (Block.ok.part holds39_62 0 1984 (by decide +kernel)))

theorem holds38_74 : Block.ok 12 data38_74 :=
  Block.pass (b := (Block.add (Block.part data39_60 3354 732) (Block.part data39_61 0 2648))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_60 3354 732 (by decide +kernel)) (Block.ok.part holds39_61 0 2648 (by decide +kernel)))

theorem holds38_73 : Block.ok 12 data38_73 :=
  Block.pass (b := (Block.part data39_60 127 3227)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_60 127 3227 (by decide +kernel))

theorem holds38_72 : Block.ok 12 data38_72 :=
  Block.pass (b := (Block.add (Block.part data39_59 1029 3056) (Block.part data39_60 0 127))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_59 1029 3056 (by decide +kernel)) (Block.ok.part holds39_60 0 127 (by decide +kernel)))

theorem holds38_71 : Block.ok 12 data38_71 :=
  Block.pass (b := (Block.add (Block.part data39_58 1890 2196) (Block.part data39_59 0 1029))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_58 1890 2196 (by decide +kernel)) (Block.ok.part holds39_59 0 1029 (by decide +kernel)))

theorem holds38_70 : Block.ok 12 data38_70 :=
  Block.pass (b := (Block.add (Block.part data39_57 2762 1323) (Block.part data39_58 0 1890))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_57 2762 1323 (by decide +kernel)) (Block.ok.part holds39_58 0 1890 (by decide +kernel)))

theorem holds38_69 : Block.ok 12 data38_69 :=
  Block.pass (b := (Block.add (Block.part data39_56 3651 435) (Block.part data39_57 0 2762))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_56 3651 435 (by decide +kernel)) (Block.ok.part holds39_57 0 2762 (by decide +kernel)))

theorem holds38_68 : Block.ok 12 data38_68 :=
  Block.pass (b := (Block.part data39_56 573 3078)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_56 573 3078 (by decide +kernel))

theorem holds38_67 : Block.ok 12 data38_67 :=
  Block.pass (b := (Block.add (Block.part data39_55 1496 2590) (Block.part data39_56 0 573))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_55 1496 2590 (by decide +kernel)) (Block.ok.part holds39_56 0 573 (by decide +kernel)))

theorem holds38_66 : Block.ok 12 data38_66 :=
  Block.pass (b := (Block.add (Block.part data39_54 2445 1640) (Block.part data39_55 0 1496))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_54 2445 1640 (by decide +kernel)) (Block.ok.part holds39_55 0 1496 (by decide +kernel)))

theorem holds38_65 : Block.ok 12 data38_65 :=
  Block.pass (b := (Block.add (Block.part data39_53 3504 582) (Block.part data39_54 0 2445))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_53 3504 582 (by decide +kernel)) (Block.ok.part holds39_54 0 2445 (by decide +kernel)))

theorem holds38_64 : Block.ok 12 data38_64 :=
  Block.pass (b := (Block.part data39_53 445 3059)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_53 445 3059 (by decide +kernel))

theorem holds38_63 : Block.ok 12 data38_63 :=
  Block.pass (b := (Block.add (Block.part data39_52 1190 2896) (Block.part data39_53 0 445))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_52 1190 2896 (by decide +kernel)) (Block.ok.part holds39_53 0 445 (by decide +kernel)))

theorem holds38_62 : Block.ok 12 data38_62 :=
  Block.pass (b := (Block.add (Block.part data39_51 1784 2301) (Block.part data39_52 0 1190))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_51 1784 2301 (by decide +kernel)) (Block.ok.part holds39_52 0 1190 (by decide +kernel)))

theorem holds38_61 : Block.ok 12 data38_61 :=
  Block.pass (b := (Block.add (Block.part data39_50 2420 1666) (Block.part data39_51 0 1784))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_50 2420 1666 (by decide +kernel)) (Block.ok.part holds39_51 0 1784 (by decide +kernel)))

theorem holds38_60 : Block.ok 12 data38_60 :=
  Block.pass (b := (Block.add (Block.part data39_49 3127 958) (Block.part data39_50 0 2420))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_49 3127 958 (by decide +kernel)) (Block.ok.part holds39_50 0 2420 (by decide +kernel)))

theorem holds38_59 : Block.ok 12 data38_59 :=
  Block.pass (b := (Block.add (Block.part data39_48 3898 188) (Block.part data39_49 0 3127))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_48 3898 188 (by decide +kernel)) (Block.ok.part holds39_49 0 3127 (by decide +kernel)))

theorem holds38_58 : Block.ok 12 data38_58 :=
  Block.pass (b := (Block.part data39_48 503 3395)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_48 503 3395 (by decide +kernel))

theorem holds38_57 : Block.ok 12 data38_57 :=
  Block.pass (b := (Block.add (Block.part data39_47 1263 2823) (Block.part data39_48 0 503))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_47 1263 2823 (by decide +kernel)) (Block.ok.part holds39_48 0 503 (by decide +kernel)))

theorem holds38_56 : Block.ok 12 data38_56 :=
  Block.pass (b := (Block.add (Block.part data39_46 2080 2005) (Block.part data39_47 0 1263))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_46 2080 2005 (by decide +kernel)) (Block.ok.part holds39_47 0 1263 (by decide +kernel)))

theorem holds38_55 : Block.ok 12 data38_55 :=
  Block.pass (b := (Block.add (Block.part data39_45 2888 1198) (Block.part data39_46 0 2080))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_45 2888 1198 (by decide +kernel)) (Block.ok.part holds39_46 0 2080 (by decide +kernel)))

theorem holds38_54 : Block.ok 12 data38_54 :=
  Block.pass (b := (Block.add (Block.part data39_44 3709 377) (Block.part data39_45 0 2888))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_44 3709 377 (by decide +kernel)) (Block.ok.part holds39_45 0 2888 (by decide +kernel)))

theorem holds38_53 : Block.ok 12 data38_53 :=
  Block.pass (b := (Block.part data39_44 249 3460)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_44 249 3460 (by decide +kernel))

theorem holds38_52 : Block.ok 12 data38_52 :=
  Block.pass (b := (Block.add (Block.part data39_43 646 3439) (Block.part data39_44 0 249))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_43 646 3439 (by decide +kernel)) (Block.ok.part holds39_44 0 249 (by decide +kernel)))

theorem holds38_51 : Block.ok 12 data38_51 :=
  Block.pass (b := (Block.add (Block.part data39_42 1220 2866) (Block.part data39_43 0 646))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_42 1220 2866 (by decide +kernel)) (Block.ok.part holds39_43 0 646 (by decide +kernel)))

theorem holds38_50 : Block.ok 12 data38_50 :=
  Block.pass (b := (Block.add (Block.part data39_41 1702 2384) (Block.part data39_42 0 1220))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_41 1702 2384 (by decide +kernel)) (Block.ok.part holds39_42 0 1220 (by decide +kernel)))

theorem holds38_49 : Block.ok 12 data38_49 :=
  Block.pass (b := (Block.add (Block.part data39_40 2104 1981) (Block.part data39_41 0 1702))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_40 2104 1981 (by decide +kernel)) (Block.ok.part holds39_41 0 1702 (by decide +kernel)))

theorem holds38_48 : Block.ok 12 data38_48 :=
  Block.pass (b := (Block.add (Block.part data39_39 2719 1367) (Block.part data39_40 0 2104))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_39 2719 1367 (by decide +kernel)) (Block.ok.part holds39_40 0 2104 (by decide +kernel)))

theorem holds38_47 : Block.ok 12 data38_47 :=
  Block.pass (b := (Block.add (Block.part data39_38 3592 493) (Block.part data39_39 0 2719))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_38 3592 493 (by decide +kernel)) (Block.ok.part holds39_39 0 2719 (by decide +kernel)))
