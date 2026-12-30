module

public import PeakReview.Proofs.Edge16S095S000.Part00005
public import PeakReview.Proofs.Edge16S095S001.Part00008
public import PeakReview.Proofs.Edge16S095S002.Part00011
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S095.Data

/-! Terminal root 16. The kernel checks every transition on 166,452 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_11 3174 698) Edge16S095S002.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_11 3174 698 (by decide +kernel)) Edge16S095S002.holds0_12)

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_10 2431 1441) (Block.part Edge16S095S002.data0_11 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_10 2431 1441 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_11 0 3174 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_9 1690 2182) (Block.part Edge16S095S002.data0_10 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_9 1690 2182 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_10 0 2431 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_8 1192 2680) (Block.part Edge16S095S002.data0_9 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_8 1192 2680 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_9 0 1690 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_7 667 3205) (Block.part Edge16S095S002.data0_8 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_7 667 3205 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_8 0 1192 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_6 382 3490) (Block.part Edge16S095S002.data0_7 0 667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_6 382 3490 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_7 0 667 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_5 14 3858) (Block.part Edge16S095S002.data0_6 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_5 14 3858 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_6 0 382 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_3 3470 402) (Block.add Edge16S095S002.data0_4 (Block.part Edge16S095S002.data0_5 0 14)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_3 3470 402 (by decide +kernel)) (Block.ok.add Edge16S095S002.holds0_4 (Block.ok.part Edge16S095S002.holds0_5 0 14 (by decide +kernel))))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_2 3003 869) (Block.part Edge16S095S002.data0_3 0 3470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_2 3003 869 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_3 0 3470 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_1 2846 1026) (Block.part Edge16S095S002.data0_2 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_1 2846 1026 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_2 0 3003 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S002.data0_0 2748 1123) (Block.part Edge16S095S002.data0_1 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S002.holds0_0 2748 1123 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_1 0 2846 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_12 2706 1166) (Block.part Edge16S095S002.data0_0 0 2748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_12 2706 1166 (by decide +kernel)) (Block.ok.part Edge16S095S002.holds0_0 0 2748 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_11 2698 1174) (Block.part Edge16S095S001.data0_12 0 2706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_11 2698 1174 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_12 0 2706 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_10 2840 1032) (Block.part Edge16S095S001.data0_11 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_10 2840 1032 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_11 0 2698 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_9 2737 1135) (Block.part Edge16S095S001.data0_10 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_9 2737 1135 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_10 0 2840 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_8 2719 1153) (Block.part Edge16S095S001.data0_9 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_8 2719 1153 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_9 0 2737 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_7 2861 1011) (Block.part Edge16S095S001.data0_8 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_7 2861 1011 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_8 0 2719 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_6 2903 969) (Block.part Edge16S095S001.data0_7 0 2861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_6 2903 969 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_7 0 2861 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_5 2702 1170) (Block.part Edge16S095S001.data0_6 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_5 2702 1170 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_6 0 2903 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_4 2672 1200) (Block.part Edge16S095S001.data0_5 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_4 2672 1200 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_5 0 2702 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_3 2710 1162) (Block.part Edge16S095S001.data0_4 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_3 2710 1162 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_4 0 2672 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_2 2658 1214) (Block.part Edge16S095S001.data0_3 0 2710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_2 2658 1214 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_3 0 2710 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_1 2790 1082) (Block.part Edge16S095S001.data0_2 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_1 2790 1082 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_2 0 2658 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S001.data0_0 2974 897) (Block.part Edge16S095S001.data0_1 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S001.holds0_0 2974 897 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_1 0 2790 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_12 3107 765) (Block.part Edge16S095S001.data0_0 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_12 3107 765 (by decide +kernel)) (Block.ok.part Edge16S095S001.holds0_0 0 2974 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_11 3280 592) (Block.part Edge16S095S000.data0_12 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_11 3280 592 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_12 0 3107 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_10 3544 328) (Block.part Edge16S095S000.data0_11 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_10 3544 328 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_11 0 3280 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.part Edge16S095S000.data0_10 220 3324)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S095S000.holds0_10 220 3324 (by decide +kernel))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_9 773 3099) (Block.part Edge16S095S000.data0_10 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_9 773 3099 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_10 0 220 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_8 1087 2785) (Block.part Edge16S095S000.data0_9 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_8 1087 2785 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_9 0 773 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_7 1358 2514) (Block.part Edge16S095S000.data0_8 0 1087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_7 1358 2514 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_8 0 1087 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_6 1747 2125) (Block.part Edge16S095S000.data0_7 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_6 1747 2125 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_7 0 1358 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_5 2883 989) (Block.part Edge16S095S000.data0_6 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_5 2883 989 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_6 0 1747 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.part Edge16S095S000.data0_5 102 2781)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S095S000.holds0_5 102 2781 (by decide +kernel))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_4 1307 2565) (Block.part Edge16S095S000.data0_5 0 102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_4 1307 2565 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_5 0 102 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_3 2427 1445) (Block.part Edge16S095S000.data0_4 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_3 2427 1445 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_4 0 1307 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part Edge16S095S000.data0_3 174 2253)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S095S000.holds0_3 174 2253 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_2 1541 2331) (Block.part Edge16S095S000.data0_3 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_2 1541 2331 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_3 0 174 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_1 2662 1210) (Block.part Edge16S095S000.data0_2 0 1541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_1 2662 1210 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_2 0 1541 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S095S000.data0_0 3161 710) (Block.part Edge16S095S000.data0_1 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S095S000.holds0_0 3161 710 (by decide +kernel)) (Block.ok.part Edge16S095S000.holds0_1 0 2662 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part Edge16S095S000.data0_0 0 3161)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S095S000.holds0_0 0 3161 (by decide +kernel))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_39 3503 460) data24_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 3503 460 (by decide +kernel)) holds24_40)
