module

public import PeakReview.Proofs.Edge16S031.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,640 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_10 863 2924) (Block.part Edge16S031S001.data0_0 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_10 863 2924 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_0 0 850 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_9 604 3183) (Block.part Edge16S031S000.data0_10 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_9 604 3183 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_10 0 863 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_8 505 3282) (Block.part Edge16S031S000.data0_9 0 604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_8 505 3282 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_9 0 604 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_7 434 3353) (Block.part Edge16S031S000.data0_8 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_7 434 3353 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_8 0 505 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_6 356 3431) (Block.part Edge16S031S000.data0_7 0 434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_6 356 3431 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_7 0 434 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_5 357 3430) (Block.part Edge16S031S000.data0_6 0 356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_5 357 3430 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_6 0 356 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_4 600 3187) (Block.part Edge16S031S000.data0_5 0 357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_4 600 3187 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_5 0 357 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_3 963 2824) (Block.part Edge16S031S000.data0_4 0 600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_3 963 2824 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_4 0 600 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_2 1377 2410) (Block.part Edge16S031S000.data0_3 0 963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_2 1377 2410 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_3 0 963 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_1 1953 1834) (Block.part Edge16S031S000.data0_2 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_1 1953 1834 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_2 0 1377 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S000.data0_0 2722 1065) (Block.part Edge16S031S000.data0_1 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S000.holds0_0 2722 1065 (by decide +kernel)) (Block.ok.part Edge16S031S000.holds0_1 0 1953 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part Edge16S031S000.data0_0 0 2722)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S031S000.holds0_0 0 2722 (by decide +kernel))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part data25_52 3613 393) data25_53)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_52 3613 393 (by decide +kernel)) holds25_53)

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part data25_51 3381 624) (Block.part data25_52 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_51 3381 624 (by decide +kernel)) (Block.ok.part holds25_52 0 3613 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part data25_50 2934 1072) (Block.part data25_51 0 3381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_50 2934 1072 (by decide +kernel)) (Block.ok.part holds25_51 0 3381 (by decide +kernel)))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_49 2468 1538) (Block.part data25_50 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_49 2468 1538 (by decide +kernel)) (Block.ok.part holds25_50 0 2934 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_48 1916 2089) (Block.part data25_49 0 2468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_48 1916 2089 (by decide +kernel)) (Block.ok.part holds25_49 0 2468 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_47 1441 2565) (Block.part data25_48 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_47 1441 2565 (by decide +kernel)) (Block.ok.part holds25_48 0 1916 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_46 759 3247) (Block.part data25_47 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_46 759 3247 (by decide +kernel)) (Block.ok.part holds25_47 0 1441 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_44 3956 50) (Block.add data25_45 (Block.part data25_46 0 759)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_44 3956 50 (by decide +kernel)) (Block.ok.add holds25_45 (Block.ok.part holds25_46 0 759 (by decide +kernel))))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_43 2958 1048) (Block.part data25_44 0 3956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_43 2958 1048 (by decide +kernel)) (Block.ok.part holds25_44 0 3956 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_42 2090 1915) (Block.part data25_43 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_42 2090 1915 (by decide +kernel)) (Block.ok.part holds25_43 0 2958 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_41 1297 2709) (Block.part data25_42 0 2090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 1297 2709 (by decide +kernel)) (Block.ok.part holds25_42 0 2090 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_40 451 3555) (Block.part data25_41 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 451 3555 (by decide +kernel)) (Block.ok.part holds25_41 0 1297 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_38 3707 299) (Block.add data25_39 (Block.part data25_40 0 451)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 3707 299 (by decide +kernel)) (Block.ok.add holds25_39 (Block.ok.part holds25_40 0 451 (by decide +kernel))))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_37 3053 953) (Block.part data25_38 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 3053 953 (by decide +kernel)) (Block.ok.part holds25_38 0 3707 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_36 2441 1564) (Block.part data25_37 0 3053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 2441 1564 (by decide +kernel)) (Block.ok.part holds25_37 0 3053 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_35 1939 2067) (Block.part data25_36 0 2441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 1939 2067 (by decide +kernel)) (Block.ok.part holds25_36 0 2441 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_34 1525 2481) (Block.part data25_35 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 1525 2481 (by decide +kernel)) (Block.ok.part holds25_35 0 1939 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_33 1026 2979) (Block.part data25_34 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 1026 2979 (by decide +kernel)) (Block.ok.part holds25_34 0 1525 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_32 469 3537) (Block.part data25_33 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 469 3537 (by decide +kernel)) (Block.ok.part holds25_33 0 1026 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_30 3866 139) (Block.add data25_31 (Block.part data25_32 0 469)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 3866 139 (by decide +kernel)) (Block.ok.add holds25_31 (Block.ok.part holds25_32 0 469 (by decide +kernel))))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_29 3211 795) (Block.part data25_30 0 3866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 3211 795 (by decide +kernel)) (Block.ok.part holds25_30 0 3866 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_28 2568 1438) (Block.part data25_29 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 2568 1438 (by decide +kernel)) (Block.ok.part holds25_29 0 3211 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_27 1892 2113) (Block.part data25_28 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1892 2113 (by decide +kernel)) (Block.ok.part holds25_28 0 2568 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_26 1082 2924) (Block.part data25_27 0 1892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 1082 2924 (by decide +kernel)) (Block.ok.part holds25_27 0 1892 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_25 232 3774) (Block.part data25_26 0 1082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 232 3774 (by decide +kernel)) (Block.ok.part holds25_26 0 1082 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_23 3340 666) (Block.add data25_24 (Block.part data25_25 0 232)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 3340 666 (by decide +kernel)) (Block.ok.add holds25_24 (Block.ok.part holds25_25 0 232 (by decide +kernel))))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_22 2576 1430) (Block.part data25_23 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 2576 1430 (by decide +kernel)) (Block.ok.part holds25_23 0 3340 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_21 1877 2128) (Block.part data25_22 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1877 2128 (by decide +kernel)) (Block.ok.part holds25_22 0 2576 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_20 1374 2632) (Block.part data25_21 0 1877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1374 2632 (by decide +kernel)) (Block.ok.part holds25_21 0 1877 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_19 885 3121) (Block.part data25_20 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 885 3121 (by decide +kernel)) (Block.ok.part holds25_20 0 1374 (by decide +kernel)))
