module

public import PeakReview.Proofs.Edge16S101.Part00072

/-! Terminal root 16. The kernel checks every transition on 166,518 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 2745 1270) (Block.add data16_15 (Block.part data16_16 0 634)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2745 1270 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 634 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_13 806 3210) (Block.part data16_14 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 806 3210 (by decide +kernel)) (Block.ok.part holds16_14 0 2745 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2866 1149) (Block.add data16_12 (Block.part data16_13 0 806)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2866 1149 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 806 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 976 3039) (Block.part data16_11 0 2866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 976 3039 (by decide +kernel)) (Block.ok.part holds16_11 0 2866 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 3133 882) (Block.add data16_9 (Block.part data16_10 0 976)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3133 882 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 976 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1256 2759) (Block.part data16_8 0 3133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1256 2759 (by decide +kernel)) (Block.ok.part holds16_8 0 3133 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3485 530) (Block.add data16_6 (Block.part data16_7 0 1256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3485 530 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1256 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1553 2462) (Block.part data16_5 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1553 2462 (by decide +kernel)) (Block.ok.part holds16_5 0 3485 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3696 319) (Block.add data16_3 (Block.part data16_4 0 1553)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3696 319 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1553 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1806 2209) (Block.part data16_2 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1806 2209 (by decide +kernel)) (Block.ok.part holds16_2 0 3696 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1806 (by decide +kernel)))

theorem holds14_27 : Block.ok 16 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_38 2842 1142) data15_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_38 2842 1142 (by decide +kernel)) holds15_39)

theorem holds14_26 : Block.ok 16 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_37 1552 2433) (Block.part data15_38 0 2842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_37 1552 2433 (by decide +kernel)) (Block.ok.part holds15_38 0 2842 (by decide +kernel)))

theorem holds14_25 : Block.ok 16 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_36 163 3821) (Block.part data15_37 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_36 163 3821 (by decide +kernel)) (Block.ok.part holds15_37 0 1552 (by decide +kernel)))

theorem holds14_24 : Block.ok 16 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_34 2688 1297) (Block.add data15_35 (Block.part data15_36 0 163)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2688 1297 (by decide +kernel)) (Block.ok.add holds15_35 (Block.ok.part holds15_36 0 163 (by decide +kernel))))

theorem holds14_23 : Block.ok 16 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_33 1064 2920) (Block.part data15_34 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 1064 2920 (by decide +kernel)) (Block.ok.part holds15_34 0 2688 (by decide +kernel)))

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_31 3479 506) (Block.add data15_32 (Block.part data15_33 0 1064)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 3479 506 (by decide +kernel)) (Block.ok.add holds15_32 (Block.ok.part holds15_33 0 1064 (by decide +kernel))))

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_30 1833 2151) (Block.part data15_31 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 1833 2151 (by decide +kernel)) (Block.ok.part holds15_31 0 3479 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_29 121 3864) (Block.part data15_30 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 121 3864 (by decide +kernel)) (Block.ok.part holds15_30 0 1833 (by decide +kernel)))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_27 2352 1632) (Block.add data15_28 (Block.part data15_29 0 121)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 2352 1632 (by decide +kernel)) (Block.ok.add holds15_28 (Block.ok.part holds15_29 0 121 (by decide +kernel))))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_26 556 3429) (Block.part data15_27 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 556 3429 (by decide +kernel)) (Block.ok.part holds15_27 0 2352 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_24 2756 1228) (Block.add data15_25 (Block.part data15_26 0 556)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2756 1228 (by decide +kernel)) (Block.ok.add holds15_25 (Block.ok.part holds15_26 0 556 (by decide +kernel))))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_23 881 3104) (Block.part data15_24 0 2756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 881 3104 (by decide +kernel)) (Block.ok.part holds15_24 0 2756 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_21 3028 957) (Block.add data15_22 (Block.part data15_23 0 881)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3028 957 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 881 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_20 1217 2767) (Block.part data15_21 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 1217 2767 (by decide +kernel)) (Block.ok.part holds15_21 0 3028 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 3431 554) (Block.add data15_19 (Block.part data15_20 0 1217)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 3431 554 (by decide +kernel)) (Block.ok.add holds15_19 (Block.ok.part holds15_20 0 1217 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 1601 2383) (Block.part data15_18 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1601 2383 (by decide +kernel)) (Block.ok.part holds15_18 0 3431 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 3740 245) (Block.add data15_16 (Block.part data15_17 0 1601)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3740 245 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 1601 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 1971 2013) (Block.part data15_15 0 3740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1971 2013 (by decide +kernel)) (Block.ok.part holds15_15 0 3740 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 106 3879) (Block.part data15_14 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 106 3879 (by decide +kernel)) (Block.ok.part holds15_14 0 1971 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 2344 1640) (Block.add data15_12 (Block.part data15_13 0 106)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2344 1640 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 106 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 598 3387) (Block.part data15_11 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 598 3387 (by decide +kernel)) (Block.ok.part holds15_11 0 2344 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 2856 1128) (Block.add data15_9 (Block.part data15_10 0 598)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2856 1128 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 598 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1026 2959) (Block.part data15_8 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1026 2959 (by decide +kernel)) (Block.ok.part holds15_8 0 2856 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3255 730) (Block.add data15_6 (Block.part data15_7 0 1026)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3255 730 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 1026 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1385 2599) (Block.part data15_5 0 3255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1385 2599 (by decide +kernel)) (Block.ok.part holds15_5 0 3255 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3526 459) (Block.add data15_3 (Block.part data15_4 0 1385)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3526 459 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1385 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1821 2163) (Block.part data15_2 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1821 2163 (by decide +kernel)) (Block.ok.part holds15_2 0 3526 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1821 (by decide +kernel)))

theorem holds13_20 : Block.ok 16 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_26 3240 716) data14_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 3240 716 (by decide +kernel)) holds14_27)

theorem holds13_19 : Block.ok 16 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_25 2330 1626) (Block.part data14_26 0 3240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 2330 1626 (by decide +kernel)) (Block.ok.part holds14_26 0 3240 (by decide +kernel)))

theorem holds13_18 : Block.ok 16 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_24 1435 2521) (Block.part data14_25 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 1435 2521 (by decide +kernel)) (Block.ok.part holds14_25 0 2330 (by decide +kernel)))
