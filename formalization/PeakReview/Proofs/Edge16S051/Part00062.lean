module

public import PeakReview.Proofs.Edge16S051.Part00055

/-! Terminal root 16. The kernel checks every transition on 169,032 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 270 3739) (Block.part data20_2 0 456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 270 3739 (by decide +kernel)) (Block.ok.part holds20_2 0 456 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 270 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_57 3615 388) data19_58)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 3615 388 (by decide +kernel)) holds19_58)

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_56 3008 994) (Block.part data19_57 0 3615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3008 994 (by decide +kernel)) (Block.ok.part holds19_57 0 3615 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_55 2438 1565) (Block.part data19_56 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 2438 1565 (by decide +kernel)) (Block.ok.part holds19_56 0 3008 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_54 1883 2119) (Block.part data19_55 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1883 2119 (by decide +kernel)) (Block.ok.part holds19_55 0 2438 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_53 1332 2671) (Block.part data19_54 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 1332 2671 (by decide +kernel)) (Block.ok.part holds19_54 0 1883 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_52 650 3352) (Block.part data19_53 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 650 3352 (by decide +kernel)) (Block.ok.part holds19_53 0 1332 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_50 3881 121) (Block.add data19_51 (Block.part data19_52 0 650)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3881 121 (by decide +kernel)) (Block.ok.add holds19_51 (Block.ok.part holds19_52 0 650 (by decide +kernel))))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_49 3061 942) (Block.part data19_50 0 3881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3061 942 (by decide +kernel)) (Block.ok.part holds19_50 0 3881 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_48 2375 1627) (Block.part data19_49 0 3061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2375 1627 (by decide +kernel)) (Block.ok.part holds19_49 0 3061 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_47 1659 2344) (Block.part data19_48 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 1659 2344 (by decide +kernel)) (Block.ok.part holds19_48 0 2375 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_46 793 3209) (Block.part data19_47 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 793 3209 (by decide +kernel)) (Block.ok.part holds19_47 0 1659 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_45 53 3950) (Block.part data19_46 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 53 3950 (by decide +kernel)) (Block.ok.part holds19_46 0 793 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_43 3266 737) (Block.add data19_44 (Block.part data19_45 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3266 737 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 53 (by decide +kernel))))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_42 2364 1638) (Block.part data19_43 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2364 1638 (by decide +kernel)) (Block.ok.part holds19_43 0 3266 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_41 1521 2482) (Block.part data19_42 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1521 2482 (by decide +kernel)) (Block.ok.part holds19_42 0 2364 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_40 753 3249) (Block.part data19_41 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 753 3249 (by decide +kernel)) (Block.ok.part holds19_41 0 1521 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_38 3936 67) (Block.add data19_39 (Block.part data19_40 0 753)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3936 67 (by decide +kernel)) (Block.ok.add holds19_39 (Block.ok.part holds19_40 0 753 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_37 3161 841) (Block.part data19_38 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3161 841 (by decide +kernel)) (Block.ok.part holds19_38 0 3936 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_36 2412 1591) (Block.part data19_37 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2412 1591 (by decide +kernel)) (Block.ok.part holds19_37 0 3161 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_35 1656 2346) (Block.part data19_36 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1656 2346 (by decide +kernel)) (Block.ok.part holds19_36 0 2412 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_34 871 3132) (Block.part data19_35 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 871 3132 (by decide +kernel)) (Block.ok.part holds19_35 0 1656 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_33 52 3950) (Block.part data19_34 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 52 3950 (by decide +kernel)) (Block.ok.part holds19_34 0 871 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_31 3223 779) (Block.add data19_32 (Block.part data19_33 0 52)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3223 779 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 52 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_30 2187 1816) (Block.part data19_31 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2187 1816 (by decide +kernel)) (Block.ok.part holds19_31 0 3223 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_29 1078 2924) (Block.part data19_30 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1078 2924 (by decide +kernel)) (Block.ok.part holds19_30 0 2187 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_28 139 3864) (Block.part data19_29 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 139 3864 (by decide +kernel)) (Block.ok.part holds19_29 0 1078 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_26 3134 869) (Block.add data19_27 (Block.part data19_28 0 139)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3134 869 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 139 (by decide +kernel))))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 2295 1707) (Block.part data19_26 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2295 1707 (by decide +kernel)) (Block.ok.part holds19_26 0 3134 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_24 1398 2605) (Block.part data19_25 0 2295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1398 2605 (by decide +kernel)) (Block.ok.part holds19_25 0 2295 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 364 3638) (Block.part data19_24 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 364 3638 (by decide +kernel)) (Block.ok.part holds19_24 0 1398 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 3464 538) (Block.add data19_22 (Block.part data19_23 0 364)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3464 538 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 364 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 2680 1323) (Block.part data19_21 0 3464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2680 1323 (by decide +kernel)) (Block.ok.part holds19_21 0 3464 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 1802 2201) (Block.part data19_20 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1802 2201 (by decide +kernel)) (Block.ok.part holds19_20 0 2680 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 972 3030) (Block.part data19_19 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 972 3030 (by decide +kernel)) (Block.ok.part holds19_19 0 1802 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 45 3958) (Block.part data19_18 0 972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 45 3958 (by decide +kernel)) (Block.ok.part holds19_18 0 972 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 3111 892) (Block.add data19_16 (Block.part data19_17 0 45)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3111 892 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 45 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 2146 1856) (Block.part data19_15 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2146 1856 (by decide +kernel)) (Block.ok.part holds19_15 0 3111 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 1230 2773) (Block.part data19_14 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1230 2773 (by decide +kernel)) (Block.ok.part holds19_14 0 2146 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 377 3625) (Block.part data19_13 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 377 3625 (by decide +kernel)) (Block.ok.part holds19_13 0 1230 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 3507 495) (Block.add data19_11 (Block.part data19_12 0 377)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3507 495 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 377 (by decide +kernel))))
