module

public import PeakReview.Proofs.Edge16S102.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,601 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 1925 2095) (Block.part data25_14 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 1925 2095 (by decide +kernel)) (Block.ok.part holds25_14 0 1542 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 1961 2060) (Block.part data25_13 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1961 2060 (by decide +kernel)) (Block.ok.part holds25_13 0 1925 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 2041 1979) (Block.part data25_12 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2041 1979 (by decide +kernel)) (Block.ok.part holds25_12 0 1961 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 2181 1839) (Block.part data25_11 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2181 1839 (by decide +kernel)) (Block.ok.part holds25_11 0 2041 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 1891 2129) (Block.part data25_10 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1891 2129 (by decide +kernel)) (Block.ok.part holds25_10 0 2181 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 1802 2219) (Block.part data25_9 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1802 2219 (by decide +kernel)) (Block.ok.part holds25_9 0 1891 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 1969 2051) (Block.part data25_8 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1969 2051 (by decide +kernel)) (Block.ok.part holds25_8 0 1802 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 1909 2111) (Block.part data25_7 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1909 2111 (by decide +kernel)) (Block.ok.part holds25_7 0 1969 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 1620 2400) (Block.part data25_6 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1620 2400 (by decide +kernel)) (Block.ok.part holds25_6 0 1909 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 1258 2763) (Block.part data25_5 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1258 2763 (by decide +kernel)) (Block.ok.part holds25_5 0 1620 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 915 3105) (Block.part data25_4 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 915 3105 (by decide +kernel)) (Block.ok.part holds25_4 0 1258 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 553 3467) (Block.part data25_3 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 553 3467 (by decide +kernel)) (Block.ok.part holds25_3 0 915 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 180 3840) (Block.part data25_2 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 180 3840 (by decide +kernel)) (Block.ok.part holds25_2 0 553 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 180 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_60 2108 1908) data24_61)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_60 2108 1908 (by decide +kernel)) holds24_61)

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_59 366 3649) (Block.part data24_60 0 2108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_59 366 3649 (by decide +kernel)) (Block.ok.part holds24_60 0 2108 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_57 2552 1464) (Block.add data24_58 (Block.part data24_59 0 366)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_57 2552 1464 (by decide +kernel)) (Block.ok.add holds24_58 (Block.ok.part holds24_59 0 366 (by decide +kernel))))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_56 537 3478) (Block.part data24_57 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_56 537 3478 (by decide +kernel)) (Block.ok.part holds24_57 0 2552 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_54 3026 990) (Block.add data24_55 (Block.part data24_56 0 537)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_54 3026 990 (by decide +kernel)) (Block.ok.add holds24_55 (Block.ok.part holds24_56 0 537 (by decide +kernel))))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_53 1364 2651) (Block.part data24_54 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_53 1364 2651 (by decide +kernel)) (Block.ok.part holds24_54 0 3026 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_51 3536 480) (Block.add data24_52 (Block.part data24_53 0 1364)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 3536 480 (by decide +kernel)) (Block.ok.add holds24_52 (Block.ok.part holds24_53 0 1364 (by decide +kernel))))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_50 1707 2308) (Block.part data24_51 0 3536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_50 1707 2308 (by decide +kernel)) (Block.ok.part holds24_51 0 3536 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_48 3759 257) (Block.add data24_49 (Block.part data24_50 0 1707)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 3759 257 (by decide +kernel)) (Block.ok.add holds24_49 (Block.ok.part holds24_50 0 1707 (by decide +kernel))))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_47 2148 1867) (Block.part data24_48 0 3759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 2148 1867 (by decide +kernel)) (Block.ok.part holds24_48 0 3759 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_46 438 3578) (Block.part data24_47 0 2148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 438 3578 (by decide +kernel)) (Block.ok.part holds24_47 0 2148 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_44 2597 1418) (Block.add data24_45 (Block.part data24_46 0 438)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 2597 1418 (by decide +kernel)) (Block.ok.add holds24_45 (Block.ok.part holds24_46 0 438 (by decide +kernel))))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_43 971 3045) (Block.part data24_44 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 971 3045 (by decide +kernel)) (Block.ok.part holds24_44 0 2597 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_41 3646 369) (Block.add data24_42 (Block.part data24_43 0 971)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 3646 369 (by decide +kernel)) (Block.ok.add holds24_42 (Block.ok.part holds24_43 0 971 (by decide +kernel))))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_40 2304 1712) (Block.part data24_41 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 2304 1712 (by decide +kernel)) (Block.ok.part holds24_41 0 3646 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 854 3162) (Block.part data24_40 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 854 3162 (by decide +kernel)) (Block.ok.part holds24_40 0 2304 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_37 3476 540) (Block.add data24_38 (Block.part data24_39 0 854)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 3476 540 (by decide +kernel)) (Block.ok.add holds24_38 (Block.ok.part holds24_39 0 854 (by decide +kernel))))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_36 1978 2038) (Block.part data24_37 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 1978 2038 (by decide +kernel)) (Block.ok.part holds24_37 0 3476 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_35 673 3342) (Block.part data24_36 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 673 3342 (by decide +kernel)) (Block.ok.part holds24_36 0 1978 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_33 3428 588) (Block.add data24_34 (Block.part data24_35 0 673)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 3428 588 (by decide +kernel)) (Block.ok.add holds24_34 (Block.ok.part holds24_35 0 673 (by decide +kernel))))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_32 2065 1950) (Block.part data24_33 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2065 1950 (by decide +kernel)) (Block.ok.part holds24_33 0 3428 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_31 488 3528) (Block.part data24_32 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 488 3528 (by decide +kernel)) (Block.ok.part holds24_32 0 2065 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_29 3010 1005) (Block.add data24_30 (Block.part data24_31 0 488)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 3010 1005 (by decide +kernel)) (Block.ok.add holds24_30 (Block.ok.part holds24_31 0 488 (by decide +kernel))))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_28 1532 2484) (Block.part data24_29 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 1532 2484 (by decide +kernel)) (Block.ok.part holds24_29 0 3010 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_27 318 3698) (Block.part data24_28 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 318 3698 (by decide +kernel)) (Block.ok.part holds24_28 0 1532 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_25 3075 941) (Block.add data24_26 (Block.part data24_27 0 318)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 3075 941 (by decide +kernel)) (Block.ok.add holds24_26 (Block.ok.part holds24_27 0 318 (by decide +kernel))))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_24 1896 2120) (Block.part data24_25 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 1896 2120 (by decide +kernel)) (Block.ok.part holds24_25 0 3075 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_23 781 3234) (Block.part data24_24 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 781 3234 (by decide +kernel)) (Block.ok.part holds24_24 0 1896 (by decide +kernel)))
