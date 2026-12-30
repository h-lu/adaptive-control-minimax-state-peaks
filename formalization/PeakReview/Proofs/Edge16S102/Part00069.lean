module

public import PeakReview.Proofs.Edge16S102.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,760 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1961 2027) (Block.part data20_7 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1961 2027 (by decide +kernel)) (Block.ok.part holds20_7 0 2152 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1851 2138) (Block.part data20_6 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1851 2138 (by decide +kernel)) (Block.ok.part holds20_6 0 1961 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1655 2333) (Block.part data20_5 0 1851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1655 2333 (by decide +kernel)) (Block.ok.part holds20_5 0 1851 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1343 2646) (Block.part data20_4 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1343 2646 (by decide +kernel)) (Block.ok.part holds20_4 0 1655 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 962 3026) (Block.part data20_3 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 962 3026 (by decide +kernel)) (Block.ok.part holds20_3 0 1343 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 499 3490) (Block.part data20_2 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 499 3490 (by decide +kernel)) (Block.ok.part holds20_2 0 962 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 499 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_43 3561 469) data19_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3561 469 (by decide +kernel)) holds19_44)

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_42 2914 1116) (Block.part data19_43 0 3561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2914 1116 (by decide +kernel)) (Block.ok.part holds19_43 0 3561 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_41 2070 1960) (Block.part data19_42 0 2914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2070 1960 (by decide +kernel)) (Block.ok.part holds19_42 0 2914 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_40 1200 2830) (Block.part data19_41 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1200 2830 (by decide +kernel)) (Block.ok.part holds19_41 0 2070 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_39 327 3703) (Block.part data19_40 0 1200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 327 3703 (by decide +kernel)) (Block.ok.part holds19_40 0 1200 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_37 3448 582) (Block.add data19_38 (Block.part data19_39 0 327)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3448 582 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 327 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_36 2518 1512) (Block.part data19_37 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2518 1512 (by decide +kernel)) (Block.ok.part holds19_37 0 3448 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_35 1719 2311) (Block.part data19_36 0 2518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1719 2311 (by decide +kernel)) (Block.ok.part holds19_36 0 2518 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_34 862 3168) (Block.part data19_35 0 1719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 862 3168 (by decide +kernel)) (Block.ok.part holds19_35 0 1719 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_33 166 3864) (Block.part data19_34 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 166 3864 (by decide +kernel)) (Block.ok.part holds19_34 0 862 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 3359 671) (Block.add data19_32 (Block.part data19_33 0 166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3359 671 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 166 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_30 2493 1537) (Block.part data19_31 0 3359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2493 1537 (by decide +kernel)) (Block.ok.part holds19_31 0 3359 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_29 1661 2369) (Block.part data19_30 0 2493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1661 2369 (by decide +kernel)) (Block.ok.part holds19_30 0 2493 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_28 761 3269) (Block.part data19_29 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 761 3269 (by decide +kernel)) (Block.ok.part holds19_29 0 1661 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 3917 113) (Block.add data19_27 (Block.part data19_28 0 761)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3917 113 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 761 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 3124 907) (Block.part data19_26 0 3917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3124 907 (by decide +kernel)) (Block.ok.part holds19_26 0 3917 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 2236 1794) (Block.part data19_25 0 3124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2236 1794 (by decide +kernel)) (Block.ok.part holds19_25 0 3124 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 1532 2498) (Block.part data19_24 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1532 2498 (by decide +kernel)) (Block.ok.part holds19_24 0 2236 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_22 1017 3013) (Block.part data19_23 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1017 3013 (by decide +kernel)) (Block.ok.part holds19_23 0 1532 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 290 3740) (Block.part data19_22 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 290 3740 (by decide +kernel)) (Block.ok.part holds19_22 0 1017 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 3498 533) (Block.add data19_20 (Block.part data19_21 0 290)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3498 533 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 290 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 2684 1346) (Block.part data19_19 0 3498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2684 1346 (by decide +kernel)) (Block.ok.part holds19_19 0 3498 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 1877 2153) (Block.part data19_18 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1877 2153 (by decide +kernel)) (Block.ok.part holds19_18 0 2684 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 1287 2743) (Block.part data19_17 0 1877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1287 2743 (by decide +kernel)) (Block.ok.part holds19_17 0 1877 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 680 3350) (Block.part data19_16 0 1287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 680 3350 (by decide +kernel)) (Block.ok.part holds19_16 0 1287 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 3989 41) (Block.add data19_14 (Block.part data19_15 0 680)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3989 41 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 680 (by decide +kernel))))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 3307 724) (Block.part data19_13 0 3989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3307 724 (by decide +kernel)) (Block.ok.part holds19_13 0 3989 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 2549 1481) (Block.part data19_12 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2549 1481 (by decide +kernel)) (Block.ok.part holds19_12 0 3307 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 1935 2095) (Block.part data19_11 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1935 2095 (by decide +kernel)) (Block.ok.part holds19_11 0 2549 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 1326 2704) (Block.part data19_10 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1326 2704 (by decide +kernel)) (Block.ok.part holds19_10 0 1935 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 767 3263) (Block.part data19_9 0 1326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 767 3263 (by decide +kernel)) (Block.ok.part holds19_9 0 1326 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 162 3868) (Block.part data19_8 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 162 3868 (by decide +kernel)) (Block.ok.part holds19_8 0 767 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 3493 537) (Block.add data19_6 (Block.part data19_7 0 162)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3493 537 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 162 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2805 1225) (Block.part data19_5 0 3493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2805 1225 (by decide +kernel)) (Block.ok.part holds19_5 0 3493 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2186 1844) (Block.part data19_4 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2186 1844 (by decide +kernel)) (Block.ok.part holds19_4 0 2805 (by decide +kernel)))
