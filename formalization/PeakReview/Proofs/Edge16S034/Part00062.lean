module

public import PeakReview.Proofs.Edge16S034.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,851 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_26 3423 590) (Block.part data20_27 0 3391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3423 590 (by decide +kernel)) (Block.ok.part holds20_27 0 3391 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_25 3392 620) (Block.part data20_26 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3392 620 (by decide +kernel)) (Block.ok.part holds20_26 0 3423 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_24 3393 620) (Block.part data20_25 0 3392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3393 620 (by decide +kernel)) (Block.ok.part holds20_25 0 3392 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_23 3461 551) (Block.part data20_24 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3461 551 (by decide +kernel)) (Block.ok.part holds20_24 0 3393 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 3443 569) (Block.part data20_23 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3443 569 (by decide +kernel)) (Block.ok.part holds20_23 0 3461 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 3342 671) (Block.part data20_22 0 3443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3342 671 (by decide +kernel)) (Block.ok.part holds20_22 0 3443 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 3169 843) (Block.part data20_21 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3169 843 (by decide +kernel)) (Block.ok.part holds20_21 0 3342 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_19 3168 845) (Block.part data20_20 0 3169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3168 845 (by decide +kernel)) (Block.ok.part holds20_20 0 3169 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_18 3062 950) (Block.part data20_19 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3062 950 (by decide +kernel)) (Block.ok.part holds20_19 0 3168 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 2964 1049) (Block.part data20_18 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2964 1049 (by decide +kernel)) (Block.ok.part holds20_18 0 3062 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 2750 1262) (Block.part data20_17 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2750 1262 (by decide +kernel)) (Block.ok.part holds20_17 0 2964 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 2612 1401) (Block.part data20_16 0 2750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2612 1401 (by decide +kernel)) (Block.ok.part holds20_16 0 2750 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 2304 1708) (Block.part data20_15 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2304 1708 (by decide +kernel)) (Block.ok.part holds20_15 0 2612 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 2176 1837) (Block.part data20_14 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2176 1837 (by decide +kernel)) (Block.ok.part holds20_14 0 2304 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 2101 1911) (Block.part data20_13 0 2176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2101 1911 (by decide +kernel)) (Block.ok.part holds20_13 0 2176 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 2151 1861) (Block.part data20_12 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2151 1861 (by decide +kernel)) (Block.ok.part holds20_12 0 2101 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 2118 1895) (Block.part data20_11 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2118 1895 (by decide +kernel)) (Block.ok.part holds20_11 0 2151 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 2039 1973) (Block.part data20_10 0 2118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2039 1973 (by decide +kernel)) (Block.ok.part holds20_10 0 2118 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1874 2139) (Block.part data20_9 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1874 2139 (by decide +kernel)) (Block.ok.part holds20_9 0 2039 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1761 2251) (Block.part data20_8 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1761 2251 (by decide +kernel)) (Block.ok.part holds20_8 0 1874 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1660 2353) (Block.part data20_7 0 1761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1660 2353 (by decide +kernel)) (Block.ok.part holds20_7 0 1761 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1554 2458) (Block.part data20_6 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1554 2458 (by decide +kernel)) (Block.ok.part holds20_6 0 1660 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1305 2708) (Block.part data20_5 0 1554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1305 2708 (by decide +kernel)) (Block.ok.part holds20_5 0 1554 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1092 2920) (Block.part data20_4 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1092 2920 (by decide +kernel)) (Block.ok.part holds20_4 0 1305 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 713 3300) (Block.part data20_3 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 713 3300 (by decide +kernel)) (Block.ok.part holds20_3 0 1092 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 384 3628) (Block.part data20_2 0 713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 384 3628 (by decide +kernel)) (Block.ok.part holds20_2 0 713 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 384 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_44 3264 721) data19_45)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3264 721 (by decide +kernel)) holds19_45)

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 2676 1309) (Block.part data19_44 0 3264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2676 1309 (by decide +kernel)) (Block.ok.part holds19_44 0 3264 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 2010 1975) (Block.part data19_43 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2010 1975 (by decide +kernel)) (Block.ok.part holds19_43 0 2676 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 1298 2687) (Block.part data19_42 0 2010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1298 2687 (by decide +kernel)) (Block.ok.part holds19_42 0 2010 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 622 3364) (Block.part data19_41 0 1298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 622 3364 (by decide +kernel)) (Block.ok.part holds19_41 0 1298 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_38 3850 135) (Block.add data19_39 (Block.part data19_40 0 622)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3850 135 (by decide +kernel)) (Block.ok.add holds19_39 (Block.ok.part holds19_40 0 622 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 3076 909) (Block.part data19_38 0 3850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3076 909 (by decide +kernel)) (Block.ok.part holds19_38 0 3850 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 2503 1482) (Block.part data19_37 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2503 1482 (by decide +kernel)) (Block.ok.part holds19_37 0 3076 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 1819 2166) (Block.part data19_36 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1819 2166 (by decide +kernel)) (Block.ok.part holds19_36 0 2503 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 1278 2708) (Block.part data19_35 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1278 2708 (by decide +kernel)) (Block.ok.part holds19_35 0 1819 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 687 3298) (Block.part data19_34 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 687 3298 (by decide +kernel)) (Block.ok.part holds19_34 0 1278 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 122 3863) (Block.part data19_33 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 122 3863 (by decide +kernel)) (Block.ok.part holds19_33 0 687 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 3509 476) (Block.add data19_31 (Block.part data19_32 0 122)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3509 476 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 122 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 2871 1114) (Block.part data19_30 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2871 1114 (by decide +kernel)) (Block.ok.part holds19_30 0 3509 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 2284 1702) (Block.part data19_29 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2284 1702 (by decide +kernel)) (Block.ok.part holds19_29 0 2871 (by decide +kernel)))
