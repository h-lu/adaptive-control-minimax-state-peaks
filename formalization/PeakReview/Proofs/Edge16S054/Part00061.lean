module

public import PeakReview.Proofs.Edge16S054.Part00054

/-! Terminal root 16. The kernel checks every transition on 166,999 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3440)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3440 (by decide +kernel))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 3137 893) data19_48)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3137 893 (by decide +kernel)) holds19_48)

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_46 2150 1880) (Block.part data19_47 0 3137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2150 1880 (by decide +kernel)) (Block.ok.part holds19_47 0 3137 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_45 1191 2839) (Block.part data19_46 0 2150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1191 2839 (by decide +kernel)) (Block.ok.part holds19_46 0 2150 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_44 188 3842) (Block.part data19_45 0 1191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 188 3842 (by decide +kernel)) (Block.ok.part holds19_45 0 1191 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 3198 831) (Block.add data19_43 (Block.part data19_44 0 188)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 3198 831 (by decide +kernel)) (Block.ok.add holds19_43 (Block.ok.part holds19_44 0 188 (by decide +kernel))))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 2232 1798) (Block.part data19_42 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2232 1798 (by decide +kernel)) (Block.ok.part holds19_42 0 3198 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 1195 2835) (Block.part data19_41 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1195 2835 (by decide +kernel)) (Block.ok.part holds19_41 0 2232 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 106 3924) (Block.part data19_40 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 106 3924 (by decide +kernel)) (Block.ok.part holds19_40 0 1195 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 3152 878) (Block.add data19_38 (Block.part data19_39 0 106)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3152 878 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 106 (by decide +kernel))))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 2188 1841) (Block.part data19_37 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2188 1841 (by decide +kernel)) (Block.ok.part holds19_37 0 3152 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 1264 2766) (Block.part data19_36 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1264 2766 (by decide +kernel)) (Block.ok.part holds19_36 0 2188 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 223 3807) (Block.part data19_35 0 1264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 223 3807 (by decide +kernel)) (Block.ok.part holds19_35 0 1264 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_32 3394 636) (Block.add data19_33 (Block.part data19_34 0 223)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3394 636 (by decide +kernel)) (Block.ok.add holds19_33 (Block.ok.part holds19_34 0 223 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_31 2573 1457) (Block.part data19_32 0 3394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 2573 1457 (by decide +kernel)) (Block.ok.part holds19_32 0 3394 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 1675 2354) (Block.part data19_31 0 2573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1675 2354 (by decide +kernel)) (Block.ok.part holds19_31 0 2573 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 708 3322) (Block.part data19_30 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 708 3322 (by decide +kernel)) (Block.ok.part holds19_30 0 1675 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_27 3737 293) (Block.add data19_28 (Block.part data19_29 0 708)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 3737 293 (by decide +kernel)) (Block.ok.add holds19_28 (Block.ok.part holds19_29 0 708 (by decide +kernel))))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_26 2876 1154) (Block.part data19_27 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2876 1154 (by decide +kernel)) (Block.ok.part holds19_27 0 3737 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_25 1955 2075) (Block.part data19_26 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1955 2075 (by decide +kernel)) (Block.ok.part holds19_26 0 2876 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 1177 2852) (Block.part data19_25 0 1955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1177 2852 (by decide +kernel)) (Block.ok.part holds19_25 0 1955 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 498 3532) (Block.part data19_24 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 498 3532 (by decide +kernel)) (Block.ok.part holds19_24 0 1177 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_21 3913 117) (Block.add data19_22 (Block.part data19_23 0 498)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3913 117 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 498 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_20 3241 789) (Block.part data19_21 0 3913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3241 789 (by decide +kernel)) (Block.ok.part holds19_21 0 3913 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 2561 1469) (Block.part data19_20 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2561 1469 (by decide +kernel)) (Block.ok.part holds19_20 0 3241 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 1984 2045) (Block.part data19_19 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1984 2045 (by decide +kernel)) (Block.ok.part holds19_19 0 2561 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 1462 2568) (Block.part data19_18 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1462 2568 (by decide +kernel)) (Block.ok.part holds19_18 0 1984 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 853 3177) (Block.part data19_17 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 853 3177 (by decide +kernel)) (Block.ok.part holds19_17 0 1462 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 283 3747) (Block.part data19_16 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 283 3747 (by decide +kernel)) (Block.ok.part holds19_16 0 853 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 3794 236) (Block.add data19_14 (Block.part data19_15 0 283)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3794 236 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 283 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 3419 610) (Block.part data19_13 0 3794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3419 610 (by decide +kernel)) (Block.ok.part holds19_13 0 3794 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 3204 826) (Block.part data19_12 0 3419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3204 826 (by decide +kernel)) (Block.ok.part holds19_12 0 3419 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 3040 990) (Block.part data19_11 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3040 990 (by decide +kernel)) (Block.ok.part holds19_11 0 3204 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 2759 1271) (Block.part data19_10 0 3040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2759 1271 (by decide +kernel)) (Block.ok.part holds19_10 0 3040 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 2476 1554) (Block.part data19_9 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2476 1554 (by decide +kernel)) (Block.ok.part holds19_9 0 2759 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 2232 1798) (Block.part data19_8 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2232 1798 (by decide +kernel)) (Block.ok.part holds19_8 0 2476 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1902 2127) (Block.part data19_7 0 2232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1902 2127 (by decide +kernel)) (Block.ok.part holds19_7 0 2232 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1433 2597) (Block.part data19_6 0 1902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1433 2597 (by decide +kernel)) (Block.ok.part holds19_6 0 1902 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1121 2909) (Block.part data19_5 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1121 2909 (by decide +kernel)) (Block.ok.part holds19_5 0 1433 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 928 3102) (Block.part data19_4 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 928 3102 (by decide +kernel)) (Block.ok.part holds19_4 0 1121 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 587 3443) (Block.part data19_3 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 587 3443 (by decide +kernel)) (Block.ok.part holds19_3 0 928 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 390 3640) (Block.part data19_2 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 390 3640 (by decide +kernel)) (Block.ok.part holds19_2 0 587 (by decide +kernel)))
