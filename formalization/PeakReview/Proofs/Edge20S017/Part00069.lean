module

public import PeakReview.Proofs.Edge20S017.Part00062

/-! Terminal root 20. The kernel checks every transition on 166,782 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 1303 2715) (Block.part data16_9 0 2078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1303 2715 (by decide +kernel)) (Block.ok.part holds16_9 0 2078 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 511 3506) (Block.part data16_8 0 1303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 511 3506 (by decide +kernel)) (Block.ok.part holds16_8 0 1303 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3659 359) (Block.add data16_6 (Block.part data16_7 0 511)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3659 359 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 511 (by decide +kernel))))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2992 1026) (Block.part data16_5 0 3659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2992 1026 (by decide +kernel)) (Block.ok.part holds16_5 0 3659 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2280 1738) (Block.part data16_4 0 2992))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2280 1738 (by decide +kernel)) (Block.ok.part holds16_4 0 2992 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1585 2433) (Block.part data16_3 0 2280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1585 2433 (by decide +kernel)) (Block.ok.part holds16_3 0 2280 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 808 3210) (Block.part data16_2 0 1585))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 808 3210 (by decide +kernel)) (Block.ok.part holds16_2 0 1585 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 808 (by decide +kernel)))

theorem holds14_33 : Block.ok 20 data14_33 :=
  Block.pass (b := (Block.add (Block.part data15_41 3117 889) data15_42)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_41 3117 889 (by decide +kernel)) holds15_42)

theorem holds14_32 : Block.ok 20 data14_32 :=
  Block.pass (b := (Block.add (Block.part data15_40 2286 1720) (Block.part data15_41 0 3117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_40 2286 1720 (by decide +kernel)) (Block.ok.part holds15_41 0 3117 (by decide +kernel)))

theorem holds14_31 : Block.ok 20 data14_31 :=
  Block.pass (b := (Block.add (Block.part data15_39 1368 2638) (Block.part data15_40 0 2286))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_39 1368 2638 (by decide +kernel)) (Block.ok.part holds15_40 0 2286 (by decide +kernel)))

theorem holds14_30 : Block.ok 20 data14_30 :=
  Block.pass (b := (Block.add (Block.part data15_38 605 3401) (Block.part data15_39 0 1368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_38 605 3401 (by decide +kernel)) (Block.ok.part holds15_39 0 1368 (by decide +kernel)))

theorem holds14_29 : Block.ok 20 data14_29 :=
  Block.pass (b := (Block.add (Block.part data15_36 3734 272) (Block.add data15_37 (Block.part data15_38 0 605)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_36 3734 272 (by decide +kernel)) (Block.ok.add holds15_37 (Block.ok.part holds15_38 0 605 (by decide +kernel))))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_35 2858 1148) (Block.part data15_36 0 3734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_35 2858 1148 (by decide +kernel)) (Block.ok.part holds15_36 0 3734 (by decide +kernel)))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_34 1846 2160) (Block.part data15_35 0 2858))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 1846 2160 (by decide +kernel)) (Block.ok.part holds15_35 0 2858 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_33 832 3174) (Block.part data15_34 0 1846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 832 3174 (by decide +kernel)) (Block.ok.part holds15_34 0 1846 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_31 3838 168) (Block.add data15_32 (Block.part data15_33 0 832)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 3838 168 (by decide +kernel)) (Block.ok.add holds15_32 (Block.ok.part holds15_33 0 832 (by decide +kernel))))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_30 2834 1172) (Block.part data15_31 0 3838))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 2834 1172 (by decide +kernel)) (Block.ok.part holds15_31 0 3838 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_29 1936 2070) (Block.part data15_30 0 2834))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 1936 2070 (by decide +kernel)) (Block.ok.part holds15_30 0 2834 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_28 975 3031) (Block.part data15_29 0 1936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 975 3031 (by decide +kernel)) (Block.ok.part holds15_29 0 1936 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_26 3978 28) (Block.add data15_27 (Block.part data15_28 0 975)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 3978 28 (by decide +kernel)) (Block.ok.add holds15_27 (Block.ok.part holds15_28 0 975 (by decide +kernel))))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_25 2805 1201) (Block.part data15_26 0 3978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 2805 1201 (by decide +kernel)) (Block.ok.part holds15_26 0 3978 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_24 1546 2460) (Block.part data15_25 0 2805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1546 2460 (by decide +kernel)) (Block.ok.part holds15_25 0 2805 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_23 521 3485) (Block.part data15_24 0 1546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 521 3485 (by decide +kernel)) (Block.ok.part holds15_24 0 1546 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_21 3502 505) (Block.add data15_22 (Block.part data15_23 0 521)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 3502 505 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 521 (by decide +kernel))))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_20 2391 1615) (Block.part data15_21 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2391 1615 (by decide +kernel)) (Block.ok.part holds15_21 0 3502 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_19 1376 2630) (Block.part data15_20 0 2391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1376 2630 (by decide +kernel)) (Block.ok.part holds15_20 0 2391 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_18 258 3748) (Block.part data15_19 0 1376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 258 3748 (by decide +kernel)) (Block.ok.part holds15_19 0 1376 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 3016 990) (Block.add data15_17 (Block.part data15_18 0 258)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3016 990 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 258 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 1711 2295) (Block.part data15_16 0 3016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1711 2295 (by decide +kernel)) (Block.ok.part holds15_16 0 3016 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 417 3589) (Block.part data15_15 0 1711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 417 3589 (by decide +kernel)) (Block.ok.part holds15_15 0 1711 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 3116 890) (Block.add data15_13 (Block.part data15_14 0 417)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3116 890 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 417 (by decide +kernel))))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 1782 2224) (Block.part data15_12 0 3116))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1782 2224 (by decide +kernel)) (Block.ok.part holds15_12 0 3116 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 575 3431) (Block.part data15_11 0 1782))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 575 3431 (by decide +kernel)) (Block.ok.part holds15_11 0 1782 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3370 636) (Block.add data15_9 (Block.part data15_10 0 575)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3370 636 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 575 (by decide +kernel))))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2373 1633) (Block.part data15_8 0 3370))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2373 1633 (by decide +kernel)) (Block.ok.part holds15_8 0 3370 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1293 2713) (Block.part data15_7 0 2373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1293 2713 (by decide +kernel)) (Block.ok.part holds15_7 0 2373 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 157 3849) (Block.part data15_6 0 1293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 157 3849 (by decide +kernel)) (Block.ok.part holds15_6 0 1293 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3080 926) (Block.add data15_4 (Block.part data15_5 0 157)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3080 926 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 157 (by decide +kernel))))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2139 1867) (Block.part data15_3 0 3080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2139 1867 (by decide +kernel)) (Block.ok.part holds15_3 0 3080 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1103 2903) (Block.part data15_2 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1103 2903 (by decide +kernel)) (Block.ok.part holds15_2 0 2139 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1103 (by decide +kernel)))
