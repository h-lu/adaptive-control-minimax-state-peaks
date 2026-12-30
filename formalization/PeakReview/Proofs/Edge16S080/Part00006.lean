module

public import PeakReview.Proofs.Edge16S080S000.Part00004
public import PeakReview.Proofs.Edge16S080S001.Part00005
public import PeakReview.Proofs.Edge16S080S002.Part00006
public import PeakReview.Proofs.Edge16S080S003.Part00007
public import PeakReview.Proofs.Edge16S080S004.Part00007
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S080.Data

/-! Terminal root 16. The kernel checks every transition on 167,339 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_9 2564 1366) Edge16S080S004.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_9 2564 1366 (by decide +kernel)) Edge16S080S004.holds0_10)

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_8 1269 2660) (Block.part Edge16S080S004.data0_9 0 2564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_8 1269 2660 (by decide +kernel)) (Block.ok.part Edge16S080S004.holds0_9 0 2564 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_6 3822 107) (Block.add Edge16S080S004.data0_7 (Block.part Edge16S080S004.data0_8 0 1269)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_6 3822 107 (by decide +kernel)) (Block.ok.add Edge16S080S004.holds0_7 (Block.ok.part Edge16S080S004.holds0_8 0 1269 (by decide +kernel))))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_5 2634 1296) (Block.part Edge16S080S004.data0_6 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_5 2634 1296 (by decide +kernel)) (Block.ok.part Edge16S080S004.holds0_6 0 3822 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_4 1517 2412) (Block.part Edge16S080S004.data0_5 0 2634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_4 1517 2412 (by decide +kernel)) (Block.ok.part Edge16S080S004.holds0_5 0 2634 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_3 378 3552) (Block.part Edge16S080S004.data0_4 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_3 378 3552 (by decide +kernel)) (Block.ok.part Edge16S080S004.holds0_4 0 1517 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_1 3189 741) (Block.add Edge16S080S004.data0_2 (Block.part Edge16S080S004.data0_3 0 378)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_1 3189 741 (by decide +kernel)) (Block.ok.add Edge16S080S004.holds0_2 (Block.ok.part Edge16S080S004.holds0_3 0 378 (by decide +kernel))))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S004.data0_0 2071 1858) (Block.part Edge16S080S004.data0_1 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S004.holds0_0 2071 1858 (by decide +kernel)) (Block.ok.part Edge16S080S004.holds0_1 0 3189 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_10 909 3021) (Block.part Edge16S080S004.data0_0 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_10 909 3021 (by decide +kernel)) (Block.ok.part Edge16S080S004.holds0_0 0 2071 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_8 3719 210) (Block.add Edge16S080S003.data0_9 (Block.part Edge16S080S003.data0_10 0 909)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_8 3719 210 (by decide +kernel)) (Block.ok.add Edge16S080S003.holds0_9 (Block.ok.part Edge16S080S003.holds0_10 0 909 (by decide +kernel))))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_7 2635 1295) (Block.part Edge16S080S003.data0_8 0 3719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_7 2635 1295 (by decide +kernel)) (Block.ok.part Edge16S080S003.holds0_8 0 3719 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_6 1510 2419) (Block.part Edge16S080S003.data0_7 0 2635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_6 1510 2419 (by decide +kernel)) (Block.ok.part Edge16S080S003.holds0_7 0 2635 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_5 316 3614) (Block.part Edge16S080S003.data0_6 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_5 316 3614 (by decide +kernel)) (Block.ok.part Edge16S080S003.holds0_6 0 1510 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_3 3048 882) (Block.add Edge16S080S003.data0_4 (Block.part Edge16S080S003.data0_5 0 316)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_3 3048 882 (by decide +kernel)) (Block.ok.add Edge16S080S003.holds0_4 (Block.ok.part Edge16S080S003.holds0_5 0 316 (by decide +kernel))))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_2 1874 2055) (Block.part Edge16S080S003.data0_3 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_2 1874 2055 (by decide +kernel)) (Block.ok.part Edge16S080S003.holds0_3 0 3048 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_1 901 3029) (Block.part Edge16S080S003.data0_2 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_1 901 3029 (by decide +kernel)) (Block.ok.part Edge16S080S003.holds0_2 0 1874 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S003.data0_0 54 3875) (Block.part Edge16S080S003.data0_1 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S003.holds0_0 54 3875 (by decide +kernel)) (Block.ok.part Edge16S080S003.holds0_1 0 901 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_9 3204 726) (Block.add Edge16S080S002.data0_10 (Block.part Edge16S080S003.data0_0 0 54)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_9 3204 726 (by decide +kernel)) (Block.ok.add Edge16S080S002.holds0_10 (Block.ok.part Edge16S080S003.holds0_0 0 54 (by decide +kernel))))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_8 2352 1577) (Block.part Edge16S080S002.data0_9 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_8 2352 1577 (by decide +kernel)) (Block.ok.part Edge16S080S002.holds0_9 0 3204 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_7 1426 2504) (Block.part Edge16S080S002.data0_8 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_7 1426 2504 (by decide +kernel)) (Block.ok.part Edge16S080S002.holds0_8 0 2352 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_6 536 3393) (Block.part Edge16S080S002.data0_7 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_6 536 3393 (by decide +kernel)) (Block.ok.part Edge16S080S002.holds0_7 0 1426 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_4 3656 273) (Block.add Edge16S080S002.data0_5 (Block.part Edge16S080S002.data0_6 0 536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_4 3656 273 (by decide +kernel)) (Block.ok.add Edge16S080S002.holds0_5 (Block.ok.part Edge16S080S002.holds0_6 0 536 (by decide +kernel))))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_3 2742 1188) (Block.part Edge16S080S002.data0_4 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_3 2742 1188 (by decide +kernel)) (Block.ok.part Edge16S080S002.holds0_4 0 3656 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_2 1815 2114) (Block.part Edge16S080S002.data0_3 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_2 1815 2114 (by decide +kernel)) (Block.ok.part Edge16S080S002.holds0_3 0 2742 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S002.data0_1 949 2981) (Block.part Edge16S080S002.data0_2 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S002.holds0_1 949 2981 (by decide +kernel)) (Block.ok.part Edge16S080S002.holds0_2 0 1815 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_10 3913 17) (Block.add Edge16S080S002.data0_0 (Block.part Edge16S080S002.data0_1 0 949)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_10 3913 17 (by decide +kernel)) (Block.ok.add Edge16S080S002.holds0_0 (Block.ok.part Edge16S080S002.holds0_1 0 949 (by decide +kernel))))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_9 3008 922) (Block.part Edge16S080S001.data0_10 0 3913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_9 3008 922 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_10 0 3913 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_8 2159 1770) (Block.part Edge16S080S001.data0_9 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_8 2159 1770 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_9 0 3008 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_7 1428 2502) (Block.part Edge16S080S001.data0_8 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_7 1428 2502 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_8 0 2159 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_6 697 3232) (Block.part Edge16S080S001.data0_7 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_6 697 3232 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_7 0 1428 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_4 3857 72) (Block.add Edge16S080S001.data0_5 (Block.part Edge16S080S001.data0_6 0 697)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_4 3857 72 (by decide +kernel)) (Block.ok.add Edge16S080S001.holds0_5 (Block.ok.part Edge16S080S001.holds0_6 0 697 (by decide +kernel))))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_3 2937 993) (Block.part Edge16S080S001.data0_4 0 3857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_3 2937 993 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_4 0 3857 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_2 2070 1859) (Block.part Edge16S080S001.data0_3 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_2 2070 1859 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_3 0 2937 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_1 1359 2571) (Block.part Edge16S080S001.data0_2 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_1 1359 2571 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_2 0 2070 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S001.data0_0 718 3211) (Block.part Edge16S080S001.data0_1 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S001.holds0_0 718 3211 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_1 0 1359 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_10 113 3817) (Block.part Edge16S080S001.data0_0 0 718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_10 113 3817 (by decide +kernel)) (Block.ok.part Edge16S080S001.holds0_0 0 718 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_8 3573 357) (Block.add Edge16S080S000.data0_9 (Block.part Edge16S080S000.data0_10 0 113)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_8 3573 357 (by decide +kernel)) (Block.ok.add Edge16S080S000.holds0_9 (Block.ok.part Edge16S080S000.holds0_10 0 113 (by decide +kernel))))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_7 3136 793) (Block.part Edge16S080S000.data0_8 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_7 3136 793 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_8 0 3573 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_6 2612 1318) (Block.part Edge16S080S000.data0_7 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_6 2612 1318 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_7 0 3136 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_5 2331 1598) (Block.part Edge16S080S000.data0_6 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_5 2331 1598 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_6 0 2612 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_4 2341 1589) (Block.part Edge16S080S000.data0_5 0 2331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_4 2341 1589 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_5 0 2331 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S080S000.data0_3 2424 1505) (Block.part Edge16S080S000.data0_4 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S080S000.holds0_3 2424 1505 (by decide +kernel)) (Block.ok.part Edge16S080S000.holds0_4 0 2341 (by decide +kernel)))
