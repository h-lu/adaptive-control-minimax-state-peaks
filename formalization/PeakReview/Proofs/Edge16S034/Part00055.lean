module

public import PeakReview.Proofs.Edge16S034.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,005 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_22 738 3246) (Block.part data21_23 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 738 3246 (by decide +kernel)) (Block.ok.part holds21_23 0 673 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_21 832 3153) (Block.part data21_22 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 832 3153 (by decide +kernel)) (Block.ok.part holds21_22 0 738 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_20 915 3069) (Block.part data21_21 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 915 3069 (by decide +kernel)) (Block.ok.part holds21_21 0 832 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_19 764 3220) (Block.part data21_20 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 764 3220 (by decide +kernel)) (Block.ok.part holds21_20 0 915 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_18 838 3146) (Block.part data21_19 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 838 3146 (by decide +kernel)) (Block.ok.part holds21_19 0 764 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_17 852 3132) (Block.part data21_18 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 852 3132 (by decide +kernel)) (Block.ok.part holds21_18 0 838 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_16 847 3137) (Block.part data21_17 0 852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 847 3137 (by decide +kernel)) (Block.ok.part holds21_17 0 852 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_15 745 3239) (Block.part data21_16 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 745 3239 (by decide +kernel)) (Block.ok.part holds21_16 0 847 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_14 716 3269) (Block.part data21_15 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 716 3269 (by decide +kernel)) (Block.ok.part holds21_15 0 745 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_13 791 3193) (Block.part data21_14 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 791 3193 (by decide +kernel)) (Block.ok.part holds21_14 0 716 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_12 766 3218) (Block.part data21_13 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 766 3218 (by decide +kernel)) (Block.ok.part holds21_13 0 791 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 595 3389) (Block.part data21_12 0 766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 595 3389 (by decide +kernel)) (Block.ok.part holds21_12 0 766 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 505 3479) (Block.part data21_11 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 505 3479 (by decide +kernel)) (Block.ok.part holds21_11 0 595 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 475 3509) (Block.part data21_10 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 475 3509 (by decide +kernel)) (Block.ok.part holds21_10 0 505 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 358 3626) (Block.part data21_9 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 358 3626 (by decide +kernel)) (Block.ok.part holds21_9 0 475 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 388 3597) (Block.part data21_8 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 388 3597 (by decide +kernel)) (Block.ok.part holds21_8 0 358 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 410 3574) (Block.part data21_7 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 410 3574 (by decide +kernel)) (Block.ok.part holds21_7 0 388 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 263 3721) (Block.part data21_6 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 263 3721 (by decide +kernel)) (Block.ok.part holds21_6 0 410 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 220 3764) (Block.part data21_5 0 263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 220 3764 (by decide +kernel)) (Block.ok.part holds21_5 0 263 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 78 3906) (Block.part data21_4 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 78 3906 (by decide +kernel)) (Block.ok.part holds21_4 0 220 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 24 3960) (Block.part data21_3 0 78))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 24 3960 (by decide +kernel)) (Block.ok.part holds21_3 0 78 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3912 72) (Block.add data21_1 (Block.part data21_2 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3912 72 (by decide +kernel)) (Block.ok.add holds21_1 (Block.ok.part holds21_2 0 24 (by decide +kernel))))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3912)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3912 (by decide +kernel))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.part data20_45 499 3514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_45 499 3514 (by decide +kernel))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_44 845 3167) (Block.part data20_45 0 499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 845 3167 (by decide +kernel)) (Block.ok.part holds20_45 0 499 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_43 1197 2816) (Block.part data20_44 0 845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1197 2816 (by decide +kernel)) (Block.ok.part holds20_44 0 845 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_42 1534 2478) (Block.part data20_43 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1534 2478 (by decide +kernel)) (Block.ok.part holds20_43 0 1197 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_41 1775 2238) (Block.part data20_42 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1775 2238 (by decide +kernel)) (Block.ok.part holds20_42 0 1534 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_40 1853 2159) (Block.part data20_41 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 1853 2159 (by decide +kernel)) (Block.ok.part holds20_41 0 1775 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_39 2113 1900) (Block.part data20_40 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2113 1900 (by decide +kernel)) (Block.ok.part holds20_40 0 1853 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_38 2353 1659) (Block.part data20_39 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2353 1659 (by decide +kernel)) (Block.ok.part holds20_39 0 2113 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_37 2546 1467) (Block.part data20_38 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2546 1467 (by decide +kernel)) (Block.ok.part holds20_38 0 2353 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_36 2592 1420) (Block.part data20_37 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2592 1420 (by decide +kernel)) (Block.ok.part holds20_37 0 2546 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_35 2657 1356) (Block.part data20_36 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 2657 1356 (by decide +kernel)) (Block.ok.part holds20_36 0 2592 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_34 2806 1206) (Block.part data20_35 0 2657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2806 1206 (by decide +kernel)) (Block.ok.part holds20_35 0 2657 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_33 2980 1032) (Block.part data20_34 0 2806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2980 1032 (by decide +kernel)) (Block.ok.part holds20_34 0 2806 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_32 2972 1041) (Block.part data20_33 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2972 1041 (by decide +kernel)) (Block.ok.part holds20_33 0 2980 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_31 3016 996) (Block.part data20_32 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3016 996 (by decide +kernel)) (Block.ok.part holds20_32 0 2972 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_30 3047 966) (Block.part data20_31 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3047 966 (by decide +kernel)) (Block.ok.part holds20_31 0 3016 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_29 3146 866) (Block.part data20_30 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3146 866 (by decide +kernel)) (Block.ok.part holds20_30 0 3047 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_28 3271 742) (Block.part data20_29 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3271 742 (by decide +kernel)) (Block.ok.part holds20_29 0 3146 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_27 3391 621) (Block.part data20_28 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3391 621 (by decide +kernel)) (Block.ok.part holds20_28 0 3271 (by decide +kernel)))
