module

public import PeakReview.Proofs.Press22.Part00050

/-! Terminal root 22. The kernel checks every transition on 146,156 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_5 : Block.ok 22 data33_5 :=
  Block.pass (b := (Block.add (Block.part data34_5 166 3894) (Block.part data34_6 0 442))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_5 166 3894 (by decide +kernel)) (Block.ok.part holds34_6 0 442 (by decide +kernel)))

theorem holds33_4 : Block.ok 22 data33_4 :=
  Block.pass (b := (Block.add (Block.part data34_3 4053 7) (Block.add data34_4 (Block.part data34_5 0 166)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_3 4053 7 (by decide +kernel)) (Block.ok.add holds34_4 (Block.ok.part holds34_5 0 166 (by decide +kernel))))

theorem holds33_3 : Block.ok 22 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_2 3885 174) (Block.part data34_3 0 4053))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 3885 174 (by decide +kernel)) (Block.ok.part holds34_3 0 4053 (by decide +kernel)))

theorem holds33_2 : Block.ok 22 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_1 3775 285) (Block.part data34_2 0 3885))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 3775 285 (by decide +kernel)) (Block.ok.part holds34_2 0 3885 (by decide +kernel)))

theorem holds33_1 : Block.ok 22 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_0 3756 303) (Block.part data34_1 0 3775))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_0 3756 303 (by decide +kernel)) (Block.ok.part holds34_1 0 3775 (by decide +kernel)))

theorem holds33_0 : Block.ok 22 data33_0 :=
  Block.pass (b := (Block.part data34_0 0 3756)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 0 3756 (by decide +kernel))

theorem holds32_61 : Block.ok 22 data32_61 :=
  Block.pass (b := (Block.part data33_62 927 3156)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_62 927 3156 (by decide +kernel))

theorem holds32_60 : Block.ok 22 data32_60 :=
  Block.pass (b := (Block.add (Block.part data33_61 1381 2701) (Block.part data33_62 0 927))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_61 1381 2701 (by decide +kernel)) (Block.ok.part holds33_62 0 927 (by decide +kernel)))

theorem holds32_59 : Block.ok 22 data32_59 :=
  Block.pass (b := (Block.add (Block.part data33_60 1600 2482) (Block.part data33_61 0 1381))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_60 1600 2482 (by decide +kernel)) (Block.ok.part holds33_61 0 1381 (by decide +kernel)))

theorem holds32_58 : Block.ok 22 data32_58 :=
  Block.pass (b := (Block.add (Block.part data33_59 1925 2157) (Block.part data33_60 0 1600))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_59 1925 2157 (by decide +kernel)) (Block.ok.part holds33_60 0 1600 (by decide +kernel)))

theorem holds32_57 : Block.ok 22 data32_57 :=
  Block.pass (b := (Block.add (Block.part data33_58 2131 1952) (Block.part data33_59 0 1925))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_58 2131 1952 (by decide +kernel)) (Block.ok.part holds33_59 0 1925 (by decide +kernel)))

theorem holds32_56 : Block.ok 22 data32_56 :=
  Block.pass (b := (Block.add (Block.part data33_57 2319 1763) (Block.part data33_58 0 2131))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_57 2319 1763 (by decide +kernel)) (Block.ok.part holds33_58 0 2131 (by decide +kernel)))

theorem holds32_55 : Block.ok 22 data32_55 :=
  Block.pass (b := (Block.add (Block.part data33_56 2670 1412) (Block.part data33_57 0 2319))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_56 2670 1412 (by decide +kernel)) (Block.ok.part holds33_57 0 2319 (by decide +kernel)))

theorem holds32_54 : Block.ok 22 data32_54 :=
  Block.pass (b := (Block.add (Block.part data33_55 2846 1236) (Block.part data33_56 0 2670))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_55 2846 1236 (by decide +kernel)) (Block.ok.part holds33_56 0 2670 (by decide +kernel)))

theorem holds32_53 : Block.ok 22 data32_53 :=
  Block.pass (b := (Block.add (Block.part data33_54 2847 1235) (Block.part data33_55 0 2846))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_54 2847 1235 (by decide +kernel)) (Block.ok.part holds33_55 0 2846 (by decide +kernel)))

theorem holds32_52 : Block.ok 22 data32_52 :=
  Block.pass (b := (Block.add (Block.part data33_53 2655 1428) (Block.part data33_54 0 2847))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_53 2655 1428 (by decide +kernel)) (Block.ok.part holds33_54 0 2847 (by decide +kernel)))

theorem holds32_51 : Block.ok 22 data32_51 :=
  Block.pass (b := (Block.add (Block.part data33_52 2420 1662) (Block.part data33_53 0 2655))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_52 2420 1662 (by decide +kernel)) (Block.ok.part holds33_53 0 2655 (by decide +kernel)))

theorem holds32_50 : Block.ok 22 data32_50 :=
  Block.pass (b := (Block.add (Block.part data33_51 2362 1720) (Block.part data33_52 0 2420))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_51 2362 1720 (by decide +kernel)) (Block.ok.part holds33_52 0 2420 (by decide +kernel)))

theorem holds32_49 : Block.ok 22 data32_49 :=
  Block.pass (b := (Block.add (Block.part data33_50 2806 1276) (Block.part data33_51 0 2362))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_50 2806 1276 (by decide +kernel)) (Block.ok.part holds33_51 0 2362 (by decide +kernel)))

theorem holds32_48 : Block.ok 22 data32_48 :=
  Block.pass (b := (Block.add (Block.part data33_49 3442 641) (Block.part data33_50 0 2806))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_49 3442 641 (by decide +kernel)) (Block.ok.part holds33_50 0 2806 (by decide +kernel)))

theorem holds32_47 : Block.ok 22 data32_47 :=
  Block.pass (b := (Block.part data33_49 282 3160)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_49 282 3160 (by decide +kernel))

theorem holds32_46 : Block.ok 22 data32_46 :=
  Block.pass (b := (Block.add (Block.part data33_48 941 3141) (Block.part data33_49 0 282))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_48 941 3141 (by decide +kernel)) (Block.ok.part holds33_49 0 282 (by decide +kernel)))

theorem holds32_45 : Block.ok 22 data32_45 :=
  Block.pass (b := (Block.add (Block.part data33_47 1444 2638) (Block.part data33_48 0 941))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_47 1444 2638 (by decide +kernel)) (Block.ok.part holds33_48 0 941 (by decide +kernel)))

theorem holds32_44 : Block.ok 22 data32_44 :=
  Block.pass (b := (Block.add (Block.part data33_46 1830 2252) (Block.part data33_47 0 1444))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_46 1830 2252 (by decide +kernel)) (Block.ok.part holds33_47 0 1444 (by decide +kernel)))

theorem holds32_43 : Block.ok 22 data32_43 :=
  Block.pass (b := (Block.add (Block.part data33_45 2260 1822) (Block.part data33_46 0 1830))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_45 2260 1822 (by decide +kernel)) (Block.ok.part holds33_46 0 1830 (by decide +kernel)))

theorem holds32_42 : Block.ok 22 data32_42 :=
  Block.pass (b := (Block.add (Block.part data33_44 2536 1547) (Block.part data33_45 0 2260))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_44 2536 1547 (by decide +kernel)) (Block.ok.part holds33_45 0 2260 (by decide +kernel)))

theorem holds32_41 : Block.ok 22 data32_41 :=
  Block.pass (b := (Block.add (Block.part data33_43 2673 1409) (Block.part data33_44 0 2536))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_43 2673 1409 (by decide +kernel)) (Block.ok.part holds33_44 0 2536 (by decide +kernel)))

theorem holds32_40 : Block.ok 22 data32_40 :=
  Block.pass (b := (Block.add (Block.part data33_42 3046 1036) (Block.part data33_43 0 2673))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_42 3046 1036 (by decide +kernel)) (Block.ok.part holds33_43 0 2673 (by decide +kernel)))

theorem holds32_39 : Block.ok 22 data32_39 :=
  Block.pass (b := (Block.add (Block.part data33_41 3411 671) (Block.part data33_42 0 3046))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_41 3411 671 (by decide +kernel)) (Block.ok.part holds33_42 0 3046 (by decide +kernel)))

theorem holds32_38 : Block.ok 22 data32_38 :=
  Block.pass (b := (Block.add (Block.part data33_40 3924 159) (Block.part data33_41 0 3411))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_40 3924 159 (by decide +kernel)) (Block.ok.part holds33_41 0 3411 (by decide +kernel)))

theorem holds32_37 : Block.ok 22 data32_37 :=
  Block.pass (b := (Block.part data33_40 192 3732)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_40 192 3732 (by decide +kernel))

theorem holds32_36 : Block.ok 22 data32_36 :=
  Block.pass (b := (Block.add (Block.part data33_39 435 3647) (Block.part data33_40 0 192))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_39 435 3647 (by decide +kernel)) (Block.ok.part holds33_40 0 192 (by decide +kernel)))

theorem holds32_35 : Block.ok 22 data32_35 :=
  Block.pass (b := (Block.add (Block.part data33_38 663 3419) (Block.part data33_39 0 435))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_38 663 3419 (by decide +kernel)) (Block.ok.part holds33_39 0 435 (by decide +kernel)))

theorem holds32_34 : Block.ok 22 data32_34 :=
  Block.pass (b := (Block.add (Block.part data33_37 735 3347) (Block.part data33_38 0 663))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_37 735 3347 (by decide +kernel)) (Block.ok.part holds33_38 0 663 (by decide +kernel)))

theorem holds32_33 : Block.ok 22 data32_33 :=
  Block.pass (b := (Block.add (Block.part data33_36 650 3432) (Block.part data33_37 0 735))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_36 650 3432 (by decide +kernel)) (Block.ok.part holds33_37 0 735 (by decide +kernel)))

theorem holds32_32 : Block.ok 22 data32_32 :=
  Block.pass (b := (Block.add (Block.part data33_35 360 3723) (Block.part data33_36 0 650))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_35 360 3723 (by decide +kernel)) (Block.ok.part holds33_36 0 650 (by decide +kernel)))
