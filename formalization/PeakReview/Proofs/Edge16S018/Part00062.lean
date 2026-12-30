module

public import PeakReview.Proofs.Edge16S018.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,181 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 3236 780) (Block.part data20_8 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3236 780 (by decide +kernel)) (Block.ok.part holds20_8 0 3737 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 2837 1179) (Block.part data20_7 0 3236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2837 1179 (by decide +kernel)) (Block.ok.part holds20_7 0 3236 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 2341 1675) (Block.part data20_6 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2341 1675 (by decide +kernel)) (Block.ok.part holds20_6 0 2837 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1869 2147) (Block.part data20_5 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1869 2147 (by decide +kernel)) (Block.ok.part holds20_5 0 2341 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1302 2714) (Block.part data20_4 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1302 2714 (by decide +kernel)) (Block.ok.part holds20_4 0 1869 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 862 3154) (Block.part data20_3 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 862 3154 (by decide +kernel)) (Block.ok.part holds20_3 0 1302 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 360 3656) (Block.part data20_2 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 360 3656 (by decide +kernel)) (Block.ok.part holds20_2 0 862 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 360 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_52 3608 368) data19_53)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3608 368 (by decide +kernel)) holds19_53)

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_51 3135 842) (Block.part data19_52 0 3608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 3135 842 (by decide +kernel)) (Block.ok.part holds19_52 0 3608 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_50 2498 1478) (Block.part data19_51 0 3135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 2498 1478 (by decide +kernel)) (Block.ok.part holds19_51 0 3135 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_49 1904 2073) (Block.part data19_50 0 2498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 1904 2073 (by decide +kernel)) (Block.ok.part holds19_50 0 2498 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_48 1161 2815) (Block.part data19_49 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 1161 2815 (by decide +kernel)) (Block.ok.part holds19_49 0 1904 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 537 3440) (Block.part data19_48 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 537 3440 (by decide +kernel)) (Block.ok.part holds19_48 0 1161 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_45 3938 38) (Block.add data19_46 (Block.part data19_47 0 537)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3938 38 (by decide +kernel)) (Block.ok.add holds19_46 (Block.ok.part holds19_47 0 537 (by decide +kernel))))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_44 3348 629) (Block.part data19_45 0 3938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3348 629 (by decide +kernel)) (Block.ok.part holds19_45 0 3938 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 2831 1145) (Block.part data19_44 0 3348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2831 1145 (by decide +kernel)) (Block.ok.part holds19_44 0 3348 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 2243 1734) (Block.part data19_43 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2243 1734 (by decide +kernel)) (Block.ok.part holds19_43 0 2831 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 1771 2205) (Block.part data19_42 0 2243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1771 2205 (by decide +kernel)) (Block.ok.part holds19_42 0 2243 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 1347 2630) (Block.part data19_41 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1347 2630 (by decide +kernel)) (Block.ok.part holds19_41 0 1771 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 841 3135) (Block.part data19_40 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 841 3135 (by decide +kernel)) (Block.ok.part holds19_40 0 1347 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_38 369 3608) (Block.part data19_39 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 369 3608 (by decide +kernel)) (Block.ok.part holds19_39 0 841 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 3795 181) (Block.add data19_37 (Block.part data19_38 0 369)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 3795 181 (by decide +kernel)) (Block.ok.add holds19_37 (Block.ok.part holds19_38 0 369 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 3156 821) (Block.part data19_36 0 3795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3156 821 (by decide +kernel)) (Block.ok.part holds19_36 0 3795 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 2622 1354) (Block.part data19_35 0 3156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2622 1354 (by decide +kernel)) (Block.ok.part holds19_35 0 3156 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 1914 2063) (Block.part data19_34 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1914 2063 (by decide +kernel)) (Block.ok.part holds19_34 0 2622 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 1375 2601) (Block.part data19_33 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1375 2601 (by decide +kernel)) (Block.ok.part holds19_33 0 1914 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 601 3376) (Block.part data19_32 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 601 3376 (by decide +kernel)) (Block.ok.part holds19_32 0 1375 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 3906 71) (Block.add data19_30 (Block.part data19_31 0 601)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3906 71 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 601 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 3337 639) (Block.part data19_29 0 3906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3337 639 (by decide +kernel)) (Block.ok.part holds19_29 0 3906 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 2752 1224) (Block.part data19_28 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2752 1224 (by decide +kernel)) (Block.ok.part holds19_28 0 3337 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 2165 1812) (Block.part data19_27 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2165 1812 (by decide +kernel)) (Block.ok.part holds19_27 0 2752 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 1542 2434) (Block.part data19_26 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1542 2434 (by decide +kernel)) (Block.ok.part holds19_26 0 2165 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 822 3155) (Block.part data19_25 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 822 3155 (by decide +kernel)) (Block.ok.part holds19_25 0 1542 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 119 3857) (Block.part data19_24 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 119 3857 (by decide +kernel)) (Block.ok.part holds19_24 0 822 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 3324 652) (Block.add data19_22 (Block.part data19_23 0 119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3324 652 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 119 (by decide +kernel))))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 2828 1149) (Block.part data19_21 0 3324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2828 1149 (by decide +kernel)) (Block.ok.part holds19_21 0 3324 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 2326 1650) (Block.part data19_20 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2326 1650 (by decide +kernel)) (Block.ok.part holds19_20 0 2828 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 1623 2353) (Block.part data19_19 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1623 2353 (by decide +kernel)) (Block.ok.part holds19_19 0 2326 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 1147 2830) (Block.part data19_18 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1147 2830 (by decide +kernel)) (Block.ok.part holds19_18 0 1623 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 522 3454) (Block.part data19_17 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 522 3454 (by decide +kernel)) (Block.ok.part holds19_17 0 1147 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 10 3967) (Block.part data19_16 0 522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 10 3967 (by decide +kernel)) (Block.ok.part holds19_16 0 522 (by decide +kernel)))
