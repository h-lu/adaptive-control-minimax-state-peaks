module

public import PeakReview.Proofs.Edge20S013.Part00020

/-! Terminal root 20. The kernel checks every transition on 166,483 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2941 994) (Block.part data20_1 0 1570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2941 994 (by decide +kernel)) (Block.ok.part holds20_1 0 1570 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2941)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2941 (by decide +kernel))

theorem holds18_55 : Block.ok 20 data18_55 :=
  Block.pass (b := (Block.part data19_45 1113 2910)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_45 1113 2910 (by decide +kernel))

theorem holds18_54 : Block.ok 20 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_44 2235 1788) (Block.part data19_45 0 1113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 2235 1788 (by decide +kernel)) (Block.ok.part holds19_45 0 1113 (by decide +kernel)))

theorem holds18_53 : Block.ok 20 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_43 3192 831) (Block.part data19_44 0 2235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3192 831 (by decide +kernel)) (Block.ok.part holds19_44 0 2235 (by decide +kernel)))

theorem holds18_52 : Block.ok 20 data18_52 :=
  Block.pass (b := (Block.part data19_43 288 2904)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_43 288 2904 (by decide +kernel))

theorem holds18_51 : Block.ok 20 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_42 1376 2646) (Block.part data19_43 0 288))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1376 2646 (by decide +kernel)) (Block.ok.part holds19_43 0 288 (by decide +kernel)))

theorem holds18_50 : Block.ok 20 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_41 2414 1609) (Block.part data19_42 0 1376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2414 1609 (by decide +kernel)) (Block.ok.part holds19_42 0 1376 (by decide +kernel)))

theorem holds18_49 : Block.ok 20 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_40 3555 468) (Block.part data19_41 0 2414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3555 468 (by decide +kernel)) (Block.ok.part holds19_41 0 2414 (by decide +kernel)))

theorem holds18_48 : Block.ok 20 data18_48 :=
  Block.pass (b := (Block.part data19_40 699 2856)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_40 699 2856 (by decide +kernel))

theorem holds18_47 : Block.ok 20 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_39 1708 2314) (Block.part data19_40 0 699))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 1708 2314 (by decide +kernel)) (Block.ok.part holds19_40 0 699 (by decide +kernel)))

theorem holds18_46 : Block.ok 20 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_38 2680 1343) (Block.part data19_39 0 1708))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2680 1343 (by decide +kernel)) (Block.ok.part holds19_39 0 1708 (by decide +kernel)))

theorem holds18_45 : Block.ok 20 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_37 3592 431) (Block.part data19_38 0 2680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3592 431 (by decide +kernel)) (Block.ok.part holds19_38 0 2680 (by decide +kernel)))

theorem holds18_44 : Block.ok 20 data18_44 :=
  Block.pass (b := (Block.part data19_37 568 3024)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_37 568 3024 (by decide +kernel))

theorem holds18_43 : Block.ok 20 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_36 1453 2569) (Block.part data19_37 0 568))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1453 2569 (by decide +kernel)) (Block.ok.part holds19_37 0 568 (by decide +kernel)))

theorem holds18_42 : Block.ok 20 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_35 2129 1894) (Block.part data19_36 0 1453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2129 1894 (by decide +kernel)) (Block.ok.part holds19_36 0 1453 (by decide +kernel)))

theorem holds18_41 : Block.ok 20 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_34 2725 1298) (Block.part data19_35 0 2129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 2725 1298 (by decide +kernel)) (Block.ok.part holds19_35 0 2129 (by decide +kernel)))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_33 3280 743) (Block.part data19_34 0 2725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3280 743 (by decide +kernel)) (Block.ok.part holds19_34 0 2725 (by decide +kernel)))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_32 3873 149) (Block.part data19_33 0 3280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3873 149 (by decide +kernel)) (Block.ok.part holds19_33 0 3280 (by decide +kernel)))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.part data19_32 331 3542)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_32 331 3542 (by decide +kernel))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_31 820 3203) (Block.part data19_32 0 331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 820 3203 (by decide +kernel)) (Block.ok.part holds19_32 0 331 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_30 1149 2874) (Block.part data19_31 0 820))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1149 2874 (by decide +kernel)) (Block.ok.part holds19_31 0 820 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_29 1587 2435) (Block.part data19_30 0 1149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1587 2435 (by decide +kernel)) (Block.ok.part holds19_30 0 1149 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_28 1901 2122) (Block.part data19_29 0 1587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1901 2122 (by decide +kernel)) (Block.ok.part holds19_29 0 1587 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_27 2341 1682) (Block.part data19_28 0 1901))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2341 1682 (by decide +kernel)) (Block.ok.part holds19_28 0 1901 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_26 2829 1193) (Block.part data19_27 0 2341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2829 1193 (by decide +kernel)) (Block.ok.part holds19_27 0 2341 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_25 3400 623) (Block.part data19_26 0 2829))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3400 623 (by decide +kernel)) (Block.ok.part holds19_26 0 2829 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_24 4021 2) (Block.part data19_25 0 3400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 4021 2 (by decide +kernel)) (Block.ok.part holds19_25 0 3400 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.part data19_24 424 3597)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_24 424 3597 (by decide +kernel))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_23 822 3200) (Block.part data19_24 0 424))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 822 3200 (by decide +kernel)) (Block.ok.part holds19_24 0 424 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_22 1139 2884) (Block.part data19_23 0 822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1139 2884 (by decide +kernel)) (Block.ok.part holds19_23 0 822 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_21 1630 2393) (Block.part data19_22 0 1139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1630 2393 (by decide +kernel)) (Block.ok.part holds19_22 0 1139 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_20 2112 1911) (Block.part data19_21 0 1630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2112 1911 (by decide +kernel)) (Block.ok.part holds19_21 0 1630 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_19 2590 1432) (Block.part data19_20 0 2112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2590 1432 (by decide +kernel)) (Block.ok.part holds19_20 0 2112 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_18 2928 1095) (Block.part data19_19 0 2590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2928 1095 (by decide +kernel)) (Block.ok.part holds19_19 0 2590 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_17 3122 901) (Block.part data19_18 0 2928))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3122 901 (by decide +kernel)) (Block.ok.part holds19_18 0 2928 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_16 3554 468) (Block.part data19_17 0 3122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3554 468 (by decide +kernel)) (Block.ok.part holds19_17 0 3122 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_15 3979 44) (Block.part data19_16 0 3554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3979 44 (by decide +kernel)) (Block.ok.part holds19_16 0 3554 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_15 223 3756)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_15 223 3756 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_14 626 3397) (Block.part data19_15 0 223))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 626 3397 (by decide +kernel)) (Block.ok.part holds19_15 0 223 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 1000 3022) (Block.part data19_14 0 626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1000 3022 (by decide +kernel)) (Block.ok.part holds19_14 0 626 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 1194 2829) (Block.part data19_13 0 1000))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1194 2829 (by decide +kernel)) (Block.ok.part holds19_13 0 1000 (by decide +kernel)))
