module

public import PeakReview.Proofs.Edge16S078.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,628 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_35 1580 2443) (Block.part data20_36 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 1580 2443 (by decide +kernel)) (Block.ok.part holds20_36 0 1762 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_34 1402 2621) (Block.part data20_35 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 1402 2621 (by decide +kernel)) (Block.ok.part holds20_35 0 1580 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_33 1142 2880) (Block.part data20_34 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 1142 2880 (by decide +kernel)) (Block.ok.part holds20_34 0 1402 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_32 969 3054) (Block.part data20_33 0 1142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 969 3054 (by decide +kernel)) (Block.ok.part holds20_33 0 1142 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_31 783 3240) (Block.part data20_32 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 783 3240 (by decide +kernel)) (Block.ok.part holds20_32 0 969 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_30 589 3433) (Block.part data20_31 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 589 3433 (by decide +kernel)) (Block.ok.part holds20_31 0 783 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_29 420 3603) (Block.part data20_30 0 589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 420 3603 (by decide +kernel)) (Block.ok.part holds20_30 0 589 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_28 200 3823) (Block.part data20_29 0 420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 200 3823 (by decide +kernel)) (Block.ok.part holds20_29 0 420 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_26 3909 114) (Block.add data20_27 (Block.part data20_28 0 200)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3909 114 (by decide +kernel)) (Block.ok.add holds20_27 (Block.ok.part holds20_28 0 200 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_25 3730 293) (Block.part data20_26 0 3909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3730 293 (by decide +kernel)) (Block.ok.part holds20_26 0 3909 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_24 3498 524) (Block.part data20_25 0 3730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3498 524 (by decide +kernel)) (Block.ok.part holds20_25 0 3730 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_23 3273 750) (Block.part data20_24 0 3498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3273 750 (by decide +kernel)) (Block.ok.part holds20_24 0 3498 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 3109 914) (Block.part data20_23 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3109 914 (by decide +kernel)) (Block.ok.part holds20_23 0 3273 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 2936 1086) (Block.part data20_22 0 3109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2936 1086 (by decide +kernel)) (Block.ok.part holds20_22 0 3109 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 2820 1203) (Block.part data20_21 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2820 1203 (by decide +kernel)) (Block.ok.part holds20_21 0 2936 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_19 2567 1456) (Block.part data20_20 0 2820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2567 1456 (by decide +kernel)) (Block.ok.part holds20_20 0 2820 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_18 2368 1654) (Block.part data20_19 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2368 1654 (by decide +kernel)) (Block.ok.part holds20_19 0 2567 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 2230 1793) (Block.part data20_18 0 2368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2230 1793 (by decide +kernel)) (Block.ok.part holds20_18 0 2368 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 2218 1805) (Block.part data20_17 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2218 1805 (by decide +kernel)) (Block.ok.part holds20_17 0 2230 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 2124 1898) (Block.part data20_16 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2124 1898 (by decide +kernel)) (Block.ok.part holds20_16 0 2218 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 2005 2018) (Block.part data20_15 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2005 2018 (by decide +kernel)) (Block.ok.part holds20_15 0 2124 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 1844 2179) (Block.part data20_14 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1844 2179 (by decide +kernel)) (Block.ok.part holds20_14 0 2005 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 1732 2290) (Block.part data20_13 0 1844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1732 2290 (by decide +kernel)) (Block.ok.part holds20_13 0 1844 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 1581 2442) (Block.part data20_12 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1581 2442 (by decide +kernel)) (Block.ok.part holds20_12 0 1732 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 1373 2650) (Block.part data20_11 0 1581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1373 2650 (by decide +kernel)) (Block.ok.part holds20_11 0 1581 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 1306 2716) (Block.part data20_10 0 1373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1306 2716 (by decide +kernel)) (Block.ok.part holds20_10 0 1373 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1291 2732) (Block.part data20_9 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1291 2732 (by decide +kernel)) (Block.ok.part holds20_9 0 1306 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1212 2811) (Block.part data20_8 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1212 2811 (by decide +kernel)) (Block.ok.part holds20_8 0 1291 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1085 2937) (Block.part data20_7 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1085 2937 (by decide +kernel)) (Block.ok.part holds20_7 0 1212 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1057 2966) (Block.part data20_6 0 1085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1057 2966 (by decide +kernel)) (Block.ok.part holds20_6 0 1085 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 962 3061) (Block.part data20_5 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 962 3061 (by decide +kernel)) (Block.ok.part holds20_5 0 1057 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 877 3145) (Block.part data20_4 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 877 3145 (by decide +kernel)) (Block.ok.part holds20_4 0 962 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 740 3283) (Block.part data20_3 0 877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 740 3283 (by decide +kernel)) (Block.ok.part holds20_3 0 877 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 438 3585) (Block.part data20_2 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 438 3585 (by decide +kernel)) (Block.ok.part holds20_2 0 740 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 438 (by decide +kernel)))

theorem holds18_85 : Block.ok 16 data18_85 :=
  Block.pass (b := (Block.add (Block.part data19_98 3002 990) data19_99)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_98 3002 990 (by decide +kernel)) holds19_99)

theorem holds18_84 : Block.ok 16 data18_84 :=
  Block.pass (b := (Block.add (Block.part data19_97 1923 2069) (Block.part data19_98 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_97 1923 2069 (by decide +kernel)) (Block.ok.part holds19_98 0 3002 (by decide +kernel)))

theorem holds18_83 : Block.ok 16 data18_83 :=
  Block.pass (b := (Block.add (Block.part data19_96 792 3200) (Block.part data19_97 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 792 3200 (by decide +kernel)) (Block.ok.part holds19_97 0 1923 (by decide +kernel)))

theorem holds18_82 : Block.ok 16 data18_82 :=
  Block.pass (b := (Block.add (Block.part data19_94 3687 305) (Block.add data19_95 (Block.part data19_96 0 792)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_94 3687 305 (by decide +kernel)) (Block.ok.add holds19_95 (Block.ok.part holds19_96 0 792 (by decide +kernel))))

theorem holds18_81 : Block.ok 16 data18_81 :=
  Block.pass (b := (Block.add (Block.part data19_93 2563 1429) (Block.part data19_94 0 3687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_93 2563 1429 (by decide +kernel)) (Block.ok.part holds19_94 0 3687 (by decide +kernel)))

theorem holds18_80 : Block.ok 16 data18_80 :=
  Block.pass (b := (Block.add (Block.part data19_92 1454 2538) (Block.part data19_93 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_92 1454 2538 (by decide +kernel)) (Block.ok.part holds19_93 0 2563 (by decide +kernel)))

theorem holds18_79 : Block.ok 16 data18_79 :=
  Block.pass (b := (Block.add (Block.part data19_91 463 3529) (Block.part data19_92 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_91 463 3529 (by decide +kernel)) (Block.ok.part holds19_92 0 1454 (by decide +kernel)))
