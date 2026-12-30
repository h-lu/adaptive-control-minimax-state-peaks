module

public import PeakReview.Proofs.Edge16S018.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,011 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_51 873 3143) (Block.part data20_52 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 873 3143 (by decide +kernel)) (Block.ok.part holds20_52 0 874 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_50 819 3197) (Block.part data20_51 0 873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 819 3197 (by decide +kernel)) (Block.ok.part holds20_51 0 873 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_49 1078 2938) (Block.part data20_50 0 819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1078 2938 (by decide +kernel)) (Block.ok.part holds20_50 0 819 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_48 1143 2873) (Block.part data20_49 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 1143 2873 (by decide +kernel)) (Block.ok.part holds20_49 0 1078 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_47 1147 2869) (Block.part data20_48 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 1147 2869 (by decide +kernel)) (Block.ok.part holds20_48 0 1143 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_46 1063 2953) (Block.part data20_47 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1063 2953 (by decide +kernel)) (Block.ok.part holds20_47 0 1147 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_45 1008 3008) (Block.part data20_46 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1008 3008 (by decide +kernel)) (Block.ok.part holds20_46 0 1063 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_44 1132 2884) (Block.part data20_45 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 1132 2884 (by decide +kernel)) (Block.ok.part holds20_45 0 1008 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_43 1266 2750) (Block.part data20_44 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1266 2750 (by decide +kernel)) (Block.ok.part holds20_44 0 1132 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_42 1498 2518) (Block.part data20_43 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1498 2518 (by decide +kernel)) (Block.ok.part holds20_43 0 1266 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_41 1584 2432) (Block.part data20_42 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1584 2432 (by decide +kernel)) (Block.ok.part holds20_42 0 1498 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_40 1675 2341) (Block.part data20_41 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 1675 2341 (by decide +kernel)) (Block.ok.part holds20_41 0 1584 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_39 1766 2250) (Block.part data20_40 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 1766 2250 (by decide +kernel)) (Block.ok.part holds20_40 0 1675 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_38 2134 1882) (Block.part data20_39 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2134 1882 (by decide +kernel)) (Block.ok.part holds20_39 0 1766 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_37 2369 1648) (Block.part data20_38 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2369 1648 (by decide +kernel)) (Block.ok.part holds20_38 0 2134 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_36 2396 1620) (Block.part data20_37 0 2369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2396 1620 (by decide +kernel)) (Block.ok.part holds20_37 0 2369 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_35 2313 1703) (Block.part data20_36 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 2313 1703 (by decide +kernel)) (Block.ok.part holds20_36 0 2396 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_34 2122 1894) (Block.part data20_35 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2122 1894 (by decide +kernel)) (Block.ok.part holds20_35 0 2313 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_33 1888 2128) (Block.part data20_34 0 2122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 1888 2128 (by decide +kernel)) (Block.ok.part holds20_34 0 2122 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 1801 2215) (Block.part data20_33 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1801 2215 (by decide +kernel)) (Block.ok.part holds20_33 0 1888 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 1655 2361) (Block.part data20_32 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1655 2361 (by decide +kernel)) (Block.ok.part holds20_32 0 1801 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 1603 2413) (Block.part data20_31 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 1603 2413 (by decide +kernel)) (Block.ok.part holds20_31 0 1655 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 1618 2398) (Block.part data20_30 0 1603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 1618 2398 (by decide +kernel)) (Block.ok.part holds20_30 0 1603 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_28 1479 2537) (Block.part data20_29 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1479 2537 (by decide +kernel)) (Block.ok.part holds20_29 0 1618 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_27 1326 2690) (Block.part data20_28 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1326 2690 (by decide +kernel)) (Block.ok.part holds20_28 0 1479 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_26 1151 2865) (Block.part data20_27 0 1326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1151 2865 (by decide +kernel)) (Block.ok.part holds20_27 0 1326 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_25 886 3130) (Block.part data20_26 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 886 3130 (by decide +kernel)) (Block.ok.part holds20_26 0 1151 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_24 561 3455) (Block.part data20_25 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 561 3455 (by decide +kernel)) (Block.ok.part holds20_25 0 886 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_23 401 3615) (Block.part data20_24 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 401 3615 (by decide +kernel)) (Block.ok.part holds20_24 0 561 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_22 222 3794) (Block.part data20_23 0 401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 222 3794 (by decide +kernel)) (Block.ok.part holds20_23 0 401 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 3963 53) (Block.add data20_21 (Block.part data20_22 0 222)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3963 53 (by decide +kernel)) (Block.ok.add holds20_21 (Block.ok.part holds20_22 0 222 (by decide +kernel))))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 3588 428) (Block.part data20_20 0 3963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3588 428 (by decide +kernel)) (Block.ok.part holds20_20 0 3963 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 3130 887) (Block.part data20_19 0 3588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3130 887 (by decide +kernel)) (Block.ok.part holds20_19 0 3588 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 2707 1309) (Block.part data20_18 0 3130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2707 1309 (by decide +kernel)) (Block.ok.part holds20_18 0 3130 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 2344 1672) (Block.part data20_17 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2344 1672 (by decide +kernel)) (Block.ok.part holds20_17 0 2707 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 2026 1990) (Block.part data20_16 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2026 1990 (by decide +kernel)) (Block.ok.part holds20_16 0 2344 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 1575 2441) (Block.part data20_15 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1575 2441 (by decide +kernel)) (Block.ok.part holds20_15 0 2026 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 1232 2784) (Block.part data20_14 0 1575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1232 2784 (by decide +kernel)) (Block.ok.part holds20_14 0 1575 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_12 865 3151) (Block.part data20_13 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 865 3151 (by decide +kernel)) (Block.ok.part holds20_13 0 1232 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_11 522 3494) (Block.part data20_12 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 522 3494 (by decide +kernel)) (Block.ok.part holds20_12 0 865 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_10 147 3869) (Block.part data20_11 0 522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 147 3869 (by decide +kernel)) (Block.ok.part holds20_11 0 522 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 3737 279) (Block.add data20_9 (Block.part data20_10 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3737 279 (by decide +kernel)) (Block.ok.add holds20_9 (Block.ok.part holds20_10 0 147 (by decide +kernel))))
