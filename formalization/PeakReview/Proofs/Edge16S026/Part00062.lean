module

public import PeakReview.Proofs.Edge16S026.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,081 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_37 1090 2886) (Block.part data20_38 0 1791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 1090 2886 (by decide +kernel)) (Block.ok.part holds20_38 0 1791 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_36 624 3352) (Block.part data20_37 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 624 3352 (by decide +kernel)) (Block.ok.part holds20_37 0 1090 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_35 72 3904) (Block.part data20_36 0 624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 72 3904 (by decide +kernel)) (Block.ok.part holds20_36 0 624 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_33 3643 333) (Block.add data20_34 (Block.part data20_35 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3643 333 (by decide +kernel)) (Block.ok.add holds20_34 (Block.ok.part holds20_35 0 72 (by decide +kernel))))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_32 3152 824) (Block.part data20_33 0 3643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3152 824 (by decide +kernel)) (Block.ok.part holds20_33 0 3643 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_31 2686 1290) (Block.part data20_32 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 2686 1290 (by decide +kernel)) (Block.ok.part holds20_32 0 3152 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_30 2292 1684) (Block.part data20_31 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2292 1684 (by decide +kernel)) (Block.ok.part holds20_31 0 2686 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_29 1917 2059) (Block.part data20_30 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 1917 2059 (by decide +kernel)) (Block.ok.part holds20_30 0 2292 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_28 1532 2444) (Block.part data20_29 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1532 2444 (by decide +kernel)) (Block.ok.part holds20_29 0 1917 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_27 1055 2921) (Block.part data20_28 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1055 2921 (by decide +kernel)) (Block.ok.part holds20_28 0 1532 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 712 3265) (Block.part data20_27 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 712 3265 (by decide +kernel)) (Block.ok.part holds20_27 0 1055 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_25 314 3662) (Block.part data20_26 0 712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 314 3662 (by decide +kernel)) (Block.ok.part holds20_26 0 712 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_24 81 3895) (Block.part data20_25 0 314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 81 3895 (by decide +kernel)) (Block.ok.part holds20_25 0 314 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 3815 161) (Block.add data20_23 (Block.part data20_24 0 81)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3815 161 (by decide +kernel)) (Block.ok.add holds20_23 (Block.ok.part holds20_24 0 81 (by decide +kernel))))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 3760 216) (Block.part data20_22 0 3815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3760 216 (by decide +kernel)) (Block.ok.part holds20_22 0 3815 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 3686 290) (Block.part data20_21 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3686 290 (by decide +kernel)) (Block.ok.part holds20_21 0 3760 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_19 3559 417) (Block.part data20_20 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3559 417 (by decide +kernel)) (Block.ok.part holds20_20 0 3686 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_18 3370 606) (Block.part data20_19 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3370 606 (by decide +kernel)) (Block.ok.part holds20_19 0 3559 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 3127 850) (Block.part data20_18 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3127 850 (by decide +kernel)) (Block.ok.part holds20_18 0 3370 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 3000 976) (Block.part data20_17 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3000 976 (by decide +kernel)) (Block.ok.part holds20_17 0 3127 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 2834 1142) (Block.part data20_16 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2834 1142 (by decide +kernel)) (Block.ok.part holds20_16 0 3000 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 2640 1336) (Block.part data20_15 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2640 1336 (by decide +kernel)) (Block.ok.part holds20_15 0 2834 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 2534 1442) (Block.part data20_14 0 2640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2534 1442 (by decide +kernel)) (Block.ok.part holds20_14 0 2640 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 2450 1526) (Block.part data20_13 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2450 1526 (by decide +kernel)) (Block.ok.part holds20_13 0 2534 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 2323 1653) (Block.part data20_12 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2323 1653 (by decide +kernel)) (Block.ok.part holds20_12 0 2450 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 2091 1885) (Block.part data20_11 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2091 1885 (by decide +kernel)) (Block.ok.part holds20_11 0 2323 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 1875 2101) (Block.part data20_10 0 2091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1875 2101 (by decide +kernel)) (Block.ok.part holds20_10 0 2091 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1729 2248) (Block.part data20_9 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1729 2248 (by decide +kernel)) (Block.ok.part holds20_9 0 1875 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1547 2429) (Block.part data20_8 0 1729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1547 2429 (by decide +kernel)) (Block.ok.part holds20_8 0 1729 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1395 2581) (Block.part data20_7 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1395 2581 (by decide +kernel)) (Block.ok.part holds20_7 0 1547 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1275 2701) (Block.part data20_6 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1275 2701 (by decide +kernel)) (Block.ok.part holds20_6 0 1395 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1002 2974) (Block.part data20_5 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1002 2974 (by decide +kernel)) (Block.ok.part holds20_5 0 1275 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 656 3320) (Block.part data20_4 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 656 3320 (by decide +kernel)) (Block.ok.part holds20_4 0 1002 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 385 3591) (Block.part data20_3 0 656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 385 3591 (by decide +kernel)) (Block.ok.part holds20_3 0 656 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 184 3792) (Block.part data20_2 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 184 3792 (by decide +kernel)) (Block.ok.part holds20_2 0 385 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 184 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_62 2890 1089) data19_63)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 2890 1089 (by decide +kernel)) holds19_63)

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_61 1795 2184) (Block.part data19_62 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 1795 2184 (by decide +kernel)) (Block.ok.part holds19_62 0 2890 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_60 710 3269) (Block.part data19_61 0 1795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 710 3269 (by decide +kernel)) (Block.ok.part holds19_61 0 1795 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_58 3427 552) (Block.add data19_59 (Block.part data19_60 0 710)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 3427 552 (by decide +kernel)) (Block.ok.add holds19_59 (Block.ok.part holds19_60 0 710 (by decide +kernel))))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_57 2309 1670) (Block.part data19_58 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 2309 1670 (by decide +kernel)) (Block.ok.part holds19_58 0 3427 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_56 1142 2836) (Block.part data19_57 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 1142 2836 (by decide +kernel)) (Block.ok.part holds19_57 0 2309 (by decide +kernel)))
