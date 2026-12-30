module

public import PeakReview.Proofs.Edge16S031.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,009 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_18 498 3507) (Block.part data25_19 0 885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 498 3507 (by decide +kernel)) (Block.ok.part holds25_19 0 885 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_16 3908 98) (Block.add data25_17 (Block.part data25_18 0 498)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3908 98 (by decide +kernel)) (Block.ok.add holds25_17 (Block.ok.part holds25_18 0 498 (by decide +kernel))))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_15 3267 738) (Block.part data25_16 0 3908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3267 738 (by decide +kernel)) (Block.ok.part holds25_16 0 3908 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_14 2628 1378) (Block.part data25_15 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 2628 1378 (by decide +kernel)) (Block.ok.part holds25_15 0 3267 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 1949 2057) (Block.part data25_14 0 2628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 1949 2057 (by decide +kernel)) (Block.ok.part holds25_14 0 2628 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 1380 2625) (Block.part data25_13 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1380 2625 (by decide +kernel)) (Block.ok.part holds25_13 0 1949 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 778 3228) (Block.part data25_12 0 1380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 778 3228 (by decide +kernel)) (Block.ok.part holds25_12 0 1380 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 183 3823) (Block.part data25_11 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 183 3823 (by decide +kernel)) (Block.ok.part holds25_11 0 778 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_8 3537 469) (Block.add data25_9 (Block.part data25_10 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3537 469 (by decide +kernel)) (Block.ok.add holds25_9 (Block.ok.part holds25_10 0 183 (by decide +kernel))))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_7 2905 1101) (Block.part data25_8 0 3537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2905 1101 (by decide +kernel)) (Block.ok.part holds25_8 0 3537 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_6 2371 1634) (Block.part data25_7 0 2905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2371 1634 (by decide +kernel)) (Block.ok.part holds25_7 0 2905 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 1953 2053) (Block.part data25_6 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1953 2053 (by decide +kernel)) (Block.ok.part holds25_6 0 2371 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 1868 2138) (Block.part data25_5 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1868 2138 (by decide +kernel)) (Block.ok.part holds25_5 0 1953 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 1982 2023) (Block.part data25_4 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1982 2023 (by decide +kernel)) (Block.ok.part holds25_4 0 1868 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2060 1946) (Block.part data25_3 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2060 1946 (by decide +kernel)) (Block.ok.part holds25_3 0 1982 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2303 1703) (Block.part data25_2 0 2060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2303 1703 (by decide +kernel)) (Block.ok.part holds25_2 0 2060 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2779 1226) (Block.part data25_1 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2779 1226 (by decide +kernel)) (Block.ok.part holds25_1 0 2303 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2779 (by decide +kernel))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.part data24_47 299 3654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_47 299 3654 (by decide +kernel))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_46 22 3930) (Block.part data24_47 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 22 3930 (by decide +kernel)) (Block.ok.part holds24_47 0 299 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_44 3735 217) (Block.add data24_45 (Block.part data24_46 0 22)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 3735 217 (by decide +kernel)) (Block.ok.add holds24_45 (Block.ok.part holds24_46 0 22 (by decide +kernel))))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_43 3217 735) (Block.part data24_44 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 3217 735 (by decide +kernel)) (Block.ok.part holds24_44 0 3735 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_42 2623 1330) (Block.part data24_43 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 2623 1330 (by decide +kernel)) (Block.ok.part holds24_43 0 3217 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_41 2101 1851) (Block.part data24_42 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 2101 1851 (by decide +kernel)) (Block.ok.part holds24_42 0 2623 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_40 1471 2482) (Block.part data24_41 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 1471 2482 (by decide +kernel)) (Block.ok.part holds24_41 0 2101 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_39 705 3247) (Block.part data24_40 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 705 3247 (by decide +kernel)) (Block.ok.part holds24_40 0 1471 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_38 48 3904) (Block.part data24_39 0 705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 48 3904 (by decide +kernel)) (Block.ok.part holds24_39 0 705 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_36 3336 616) (Block.add data24_37 (Block.part data24_38 0 48)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 3336 616 (by decide +kernel)) (Block.ok.add holds24_37 (Block.ok.part holds24_38 0 48 (by decide +kernel))))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_35 2811 1142) (Block.part data24_36 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 2811 1142 (by decide +kernel)) (Block.ok.part holds24_36 0 3336 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_34 2184 1768) (Block.part data24_35 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 2184 1768 (by decide +kernel)) (Block.ok.part holds24_35 0 2811 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_33 1630 2322) (Block.part data24_34 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 1630 2322 (by decide +kernel)) (Block.ok.part holds24_34 0 2184 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_32 929 3024) (Block.part data24_33 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 929 3024 (by decide +kernel)) (Block.ok.part holds24_33 0 1630 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_31 263 3689) (Block.part data24_32 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 263 3689 (by decide +kernel)) (Block.ok.part holds24_32 0 929 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_29 3475 477) (Block.add data24_30 (Block.part data24_31 0 263)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 3475 477 (by decide +kernel)) (Block.ok.add holds24_30 (Block.ok.part holds24_31 0 263 (by decide +kernel))))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_28 2728 1224) (Block.part data24_29 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 2728 1224 (by decide +kernel)) (Block.ok.part holds24_29 0 3475 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_27 2367 1586) (Block.part data24_28 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 2367 1586 (by decide +kernel)) (Block.ok.part holds24_28 0 2728 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_26 1844 2108) (Block.part data24_27 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 1844 2108 (by decide +kernel)) (Block.ok.part holds24_27 0 2367 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_25 1377 2576) (Block.part data24_26 0 1844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 1377 2576 (by decide +kernel)) (Block.ok.part holds24_26 0 1844 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_24 700 3252) (Block.part data24_25 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 700 3252 (by decide +kernel)) (Block.ok.part holds24_25 0 1377 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_22 3876 77) (Block.add data24_23 (Block.part data24_24 0 700)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3876 77 (by decide +kernel)) (Block.ok.add holds24_23 (Block.ok.part holds24_24 0 700 (by decide +kernel))))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_21 2866 1086) (Block.part data24_22 0 3876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 2866 1086 (by decide +kernel)) (Block.ok.part holds24_22 0 3876 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_20 1763 2190) (Block.part data24_21 0 2866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 1763 2190 (by decide +kernel)) (Block.ok.part holds24_21 0 2866 (by decide +kernel)))
