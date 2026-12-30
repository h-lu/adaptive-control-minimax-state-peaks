module

public import PeakReview.Proofs.Edge16S080.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,737 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_13 804 3158) (Block.part data22_14 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 804 3158 (by decide +kernel)) (Block.ok.part holds22_14 0 109 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_12 1563 2400) (Block.part data22_13 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1563 2400 (by decide +kernel)) (Block.ok.part holds22_13 0 804 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_11 2335 1627) (Block.part data22_12 0 1563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2335 1627 (by decide +kernel)) (Block.ok.part holds22_12 0 1563 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_10 3194 768) (Block.part data22_11 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3194 768 (by decide +kernel)) (Block.ok.part holds22_11 0 2335 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_10 119 3075)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 119 3075 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 1015 2948) (Block.part data22_10 0 119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1015 2948 (by decide +kernel)) (Block.ok.part holds22_10 0 119 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_8 1926 2036) (Block.part data22_9 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1926 2036 (by decide +kernel)) (Block.ok.part holds22_9 0 1015 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_7 2940 1022) (Block.part data22_8 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2940 1022 (by decide +kernel)) (Block.ok.part holds22_8 0 1926 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 3847 116) (Block.part data22_7 0 2940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3847 116 (by decide +kernel)) (Block.ok.part holds22_7 0 2940 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_6 865 2982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 865 2982 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 1853 2109) (Block.part data22_6 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1853 2109 (by decide +kernel)) (Block.ok.part holds22_6 0 865 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2834 1128) (Block.part data22_5 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2834 1128 (by decide +kernel)) (Block.ok.part holds22_5 0 1853 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 3775 188) (Block.part data22_4 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3775 188 (by decide +kernel)) (Block.ok.part holds22_4 0 2834 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 768 3007)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 768 3007 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 1763 2199) (Block.part data22_3 0 768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1763 2199 (by decide +kernel)) (Block.ok.part holds22_3 0 768 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2976 986) (Block.part data22_2 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2976 986 (by decide +kernel)) (Block.ok.part holds22_2 0 1763 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 506 2470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 506 2470 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2078 1884) (Block.part data22_1 0 506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2078 1884 (by decide +kernel)) (Block.ok.part holds22_1 0 506 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2078)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2078 (by decide +kernel))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.part data21_52 1085 2940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_52 1085 2940 (by decide +kernel))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_51 1883 2141) (Block.part data21_52 0 1085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 1883 2141 (by decide +kernel)) (Block.ok.part holds21_52 0 1085 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_50 2462 1563) (Block.part data21_51 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2462 1563 (by decide +kernel)) (Block.ok.part holds21_51 0 1883 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_49 3024 1000) (Block.part data21_50 0 2462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 3024 1000 (by decide +kernel)) (Block.ok.part holds21_50 0 2462 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_48 3645 380) (Block.part data21_49 0 3024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3645 380 (by decide +kernel)) (Block.ok.part holds21_49 0 3024 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.part data21_48 71 3574)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_48 71 3574 (by decide +kernel))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_47 331 3693) (Block.part data21_48 0 71))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 331 3693 (by decide +kernel)) (Block.ok.part holds21_48 0 71 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_46 596 3429) (Block.part data21_47 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 596 3429 (by decide +kernel)) (Block.ok.part holds21_47 0 331 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_45 1081 2943) (Block.part data21_46 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1081 2943 (by decide +kernel)) (Block.ok.part holds21_46 0 596 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_44 1566 2459) (Block.part data21_45 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1566 2459 (by decide +kernel)) (Block.ok.part holds21_45 0 1081 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_43 1798 2226) (Block.part data21_44 0 1566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1798 2226 (by decide +kernel)) (Block.ok.part holds21_44 0 1566 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_42 2017 2008) (Block.part data21_43 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2017 2008 (by decide +kernel)) (Block.ok.part holds21_43 0 1798 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_41 2393 1631) (Block.part data21_42 0 2017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2393 1631 (by decide +kernel)) (Block.ok.part holds21_42 0 2017 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_40 2870 1155) (Block.part data21_41 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2870 1155 (by decide +kernel)) (Block.ok.part holds21_41 0 2393 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_39 3151 873) (Block.part data21_40 0 2870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3151 873 (by decide +kernel)) (Block.ok.part holds21_40 0 2870 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_38 3413 612) (Block.part data21_39 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3413 612 (by decide +kernel)) (Block.ok.part holds21_39 0 3151 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_37 3485 539) (Block.part data21_38 0 3413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3485 539 (by decide +kernel)) (Block.ok.part holds21_38 0 3413 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_36 3735 290) (Block.part data21_37 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3735 290 (by decide +kernel)) (Block.ok.part holds21_37 0 3485 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.part data21_36 146 3589)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_36 146 3589 (by decide +kernel))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_35 587 3437) (Block.part data21_36 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 587 3437 (by decide +kernel)) (Block.ok.part holds21_36 0 146 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_34 1001 3024) (Block.part data21_35 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1001 3024 (by decide +kernel)) (Block.ok.part holds21_35 0 587 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_33 1510 2514) (Block.part data21_34 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1510 2514 (by decide +kernel)) (Block.ok.part holds21_34 0 1001 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_32 2161 1864) (Block.part data21_33 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2161 1864 (by decide +kernel)) (Block.ok.part holds21_33 0 1510 (by decide +kernel)))
