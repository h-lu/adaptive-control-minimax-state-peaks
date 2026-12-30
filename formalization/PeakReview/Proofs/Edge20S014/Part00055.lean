module

public import PeakReview.Proofs.Edge20S014.Part00048

/-! Terminal root 20. The kernel checks every transition on 168,451 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 511 3493) (Block.part data16_2 0 1026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 511 3493 (by decide +kernel)) (Block.ok.part holds16_2 0 1026 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 511))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 511 (by decide +kernel)))

theorem holds14_48 : Block.ok 20 data14_48 :=
  Block.pass (b := (Block.add (Block.part data15_60 3063 938) data15_61)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_60 3063 938 (by decide +kernel)) holds15_61)

theorem holds14_47 : Block.ok 20 data14_47 :=
  Block.pass (b := (Block.add (Block.part data15_59 2169 1833) (Block.part data15_60 0 3063))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_59 2169 1833 (by decide +kernel)) (Block.ok.part holds15_60 0 3063 (by decide +kernel)))

theorem holds14_46 : Block.ok 20 data14_46 :=
  Block.pass (b := (Block.add (Block.part data15_58 1166 2835) (Block.part data15_59 0 2169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_58 1166 2835 (by decide +kernel)) (Block.ok.part holds15_59 0 2169 (by decide +kernel)))

theorem holds14_45 : Block.ok 20 data14_45 :=
  Block.pass (b := (Block.add (Block.part data15_57 169 3832) (Block.part data15_58 0 1166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_57 169 3832 (by decide +kernel)) (Block.ok.part holds15_58 0 1166 (by decide +kernel)))

theorem holds14_44 : Block.ok 20 data14_44 :=
  Block.pass (b := (Block.add (Block.part data15_55 2943 1058) (Block.add data15_56 (Block.part data15_57 0 169)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_55 2943 1058 (by decide +kernel)) (Block.ok.add holds15_56 (Block.ok.part holds15_57 0 169 (by decide +kernel))))

theorem holds14_43 : Block.ok 20 data14_43 :=
  Block.pass (b := (Block.add (Block.part data15_54 1839 2162) (Block.part data15_55 0 2943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_54 1839 2162 (by decide +kernel)) (Block.ok.part holds15_55 0 2943 (by decide +kernel)))

theorem holds14_42 : Block.ok 20 data14_42 :=
  Block.pass (b := (Block.add (Block.part data15_53 680 3322) (Block.part data15_54 0 1839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_53 680 3322 (by decide +kernel)) (Block.ok.part holds15_54 0 1839 (by decide +kernel)))

theorem holds14_41 : Block.ok 20 data14_41 :=
  Block.pass (b := (Block.add (Block.part data15_51 3620 381) (Block.add data15_52 (Block.part data15_53 0 680)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_51 3620 381 (by decide +kernel)) (Block.ok.add holds15_52 (Block.ok.part holds15_53 0 680 (by decide +kernel))))

theorem holds14_40 : Block.ok 20 data14_40 :=
  Block.pass (b := (Block.add (Block.part data15_50 2554 1448) (Block.part data15_51 0 3620))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_50 2554 1448 (by decide +kernel)) (Block.ok.part holds15_51 0 3620 (by decide +kernel)))

theorem holds14_39 : Block.ok 20 data14_39 :=
  Block.pass (b := (Block.add (Block.part data15_49 1515 2486) (Block.part data15_50 0 2554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_49 1515 2486 (by decide +kernel)) (Block.ok.part holds15_50 0 2554 (by decide +kernel)))

theorem holds14_38 : Block.ok 20 data14_38 :=
  Block.pass (b := (Block.add (Block.part data15_48 554 3447) (Block.part data15_49 0 1515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_48 554 3447 (by decide +kernel)) (Block.ok.part holds15_49 0 1515 (by decide +kernel)))

theorem holds14_37 : Block.ok 20 data14_37 :=
  Block.pass (b := (Block.add (Block.part data15_46 3535 466) (Block.add data15_47 (Block.part data15_48 0 554)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_46 3535 466 (by decide +kernel)) (Block.ok.add holds15_47 (Block.ok.part holds15_48 0 554 (by decide +kernel))))

theorem holds14_36 : Block.ok 20 data14_36 :=
  Block.pass (b := (Block.add (Block.part data15_45 2379 1622) (Block.part data15_46 0 3535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_45 2379 1622 (by decide +kernel)) (Block.ok.part holds15_46 0 3535 (by decide +kernel)))

theorem holds14_35 : Block.ok 20 data14_35 :=
  Block.pass (b := (Block.add (Block.part data15_44 1318 2684) (Block.part data15_45 0 2379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_44 1318 2684 (by decide +kernel)) (Block.ok.part holds15_45 0 2379 (by decide +kernel)))

theorem holds14_34 : Block.ok 20 data14_34 :=
  Block.pass (b := (Block.add (Block.part data15_43 326 3675) (Block.part data15_44 0 1318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_43 326 3675 (by decide +kernel)) (Block.ok.part holds15_44 0 1318 (by decide +kernel)))

theorem holds14_33 : Block.ok 20 data14_33 :=
  Block.pass (b := (Block.add (Block.part data15_41 3133 869) (Block.add data15_42 (Block.part data15_43 0 326)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_41 3133 869 (by decide +kernel)) (Block.ok.add holds15_42 (Block.ok.part holds15_43 0 326 (by decide +kernel))))

theorem holds14_32 : Block.ok 20 data14_32 :=
  Block.pass (b := (Block.add (Block.part data15_40 2047 1954) (Block.part data15_41 0 3133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_40 2047 1954 (by decide +kernel)) (Block.ok.part holds15_41 0 3133 (by decide +kernel)))

theorem holds14_31 : Block.ok 20 data14_31 :=
  Block.pass (b := (Block.add (Block.part data15_39 986 3015) (Block.part data15_40 0 2047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_39 986 3015 (by decide +kernel)) (Block.ok.part holds15_40 0 2047 (by decide +kernel)))

theorem holds14_30 : Block.ok 20 data14_30 :=
  Block.pass (b := (Block.add (Block.part data15_37 3830 171) (Block.add data15_38 (Block.part data15_39 0 986)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_37 3830 171 (by decide +kernel)) (Block.ok.add holds15_38 (Block.ok.part holds15_39 0 986 (by decide +kernel))))

theorem holds14_29 : Block.ok 20 data14_29 :=
  Block.pass (b := (Block.add (Block.part data15_36 2688 1313) (Block.part data15_37 0 3830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_36 2688 1313 (by decide +kernel)) (Block.ok.part holds15_37 0 3830 (by decide +kernel)))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_35 1482 2520) (Block.part data15_36 0 2688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_35 1482 2520 (by decide +kernel)) (Block.ok.part holds15_36 0 2688 (by decide +kernel)))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_34 386 3615) (Block.part data15_35 0 1482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 386 3615 (by decide +kernel)) (Block.ok.part holds15_35 0 1482 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_32 3243 759) (Block.add data15_33 (Block.part data15_34 0 386)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 3243 759 (by decide +kernel)) (Block.ok.add holds15_33 (Block.ok.part holds15_34 0 386 (by decide +kernel))))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_31 2125 1876) (Block.part data15_32 0 3243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 2125 1876 (by decide +kernel)) (Block.ok.part holds15_32 0 3243 (by decide +kernel)))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_30 1090 2911) (Block.part data15_31 0 2125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 1090 2911 (by decide +kernel)) (Block.ok.part holds15_31 0 2125 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_28 3902 99) (Block.add data15_29 (Block.part data15_30 0 1090)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 3902 99 (by decide +kernel)) (Block.ok.add holds15_29 (Block.ok.part holds15_30 0 1090 (by decide +kernel))))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_27 2811 1190) (Block.part data15_28 0 3902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 2811 1190 (by decide +kernel)) (Block.ok.part holds15_28 0 3902 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_26 1538 2464) (Block.part data15_27 0 2811))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 1538 2464 (by decide +kernel)) (Block.ok.part holds15_27 0 2811 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_25 378 3623) (Block.part data15_26 0 1538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 378 3623 (by decide +kernel)) (Block.ok.part holds15_26 0 1538 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 3140 862) (Block.add data15_24 (Block.part data15_25 0 378)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 3140 862 (by decide +kernel)) (Block.ok.add holds15_24 (Block.ok.part holds15_25 0 378 (by decide +kernel))))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_22 2065 1936) (Block.part data15_23 0 3140))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 2065 1936 (by decide +kernel)) (Block.ok.part holds15_23 0 3140 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_21 941 3060) (Block.part data15_22 0 2065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 941 3060 (by decide +kernel)) (Block.ok.part holds15_22 0 2065 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_20 41 3961) (Block.part data15_21 0 941))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 41 3961 (by decide +kernel)) (Block.ok.part holds15_21 0 941 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 3001 1000) (Block.add data15_19 (Block.part data15_20 0 41)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 3001 1000 (by decide +kernel)) (Block.ok.add holds15_19 (Block.ok.part holds15_20 0 41 (by decide +kernel))))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 1759 2243) (Block.part data15_18 0 3001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1759 2243 (by decide +kernel)) (Block.ok.part holds15_18 0 3001 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 716 3285) (Block.part data15_17 0 1759))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 716 3285 (by decide +kernel)) (Block.ok.part holds15_17 0 1759 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 3812 190) (Block.add data15_15 (Block.part data15_16 0 716)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3812 190 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 716 (by decide +kernel))))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 2841 1160) (Block.part data15_14 0 3812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2841 1160 (by decide +kernel)) (Block.ok.part holds15_14 0 3812 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 1875 2126) (Block.part data15_13 0 2841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1875 2126 (by decide +kernel)) (Block.ok.part holds15_13 0 2841 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 802 3200) (Block.part data15_12 0 1875))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 802 3200 (by decide +kernel)) (Block.ok.part holds15_12 0 1875 (by decide +kernel)))
