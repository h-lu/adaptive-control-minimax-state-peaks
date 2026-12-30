module

public import PeakReview.Proofs.Edge16S021.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,043 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 1167 2843) (Block.part data19_13 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1167 2843 (by decide +kernel)) (Block.ok.part holds19_13 0 1760 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 580 3429) (Block.part data19_12 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 580 3429 (by decide +kernel)) (Block.ok.part holds19_12 0 1167 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 105 3905) (Block.part data19_11 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 105 3905 (by decide +kernel)) (Block.ok.part holds19_11 0 580 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3542 467) (Block.add data19_9 (Block.part data19_10 0 105)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3542 467 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 105 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3064 946) (Block.part data19_8 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3064 946 (by decide +kernel)) (Block.ok.part holds19_8 0 3542 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2540 1470) (Block.part data19_7 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2540 1470 (by decide +kernel)) (Block.ok.part holds19_7 0 3064 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2008 2001) (Block.part data19_6 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2008 2001 (by decide +kernel)) (Block.ok.part holds19_6 0 2540 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1523 2487) (Block.part data19_5 0 2008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1523 2487 (by decide +kernel)) (Block.ok.part holds19_5 0 2008 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1038 2972) (Block.part data19_4 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1038 2972 (by decide +kernel)) (Block.ok.part holds19_4 0 1523 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 615 3394) (Block.part data19_3 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 615 3394 (by decide +kernel)) (Block.ok.part holds19_3 0 1038 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 303 3707) (Block.part data19_2 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 303 3707 (by decide +kernel)) (Block.ok.part holds19_2 0 615 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 303 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_39 3006 1019) data18_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3006 1019 (by decide +kernel)) holds18_40)

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_38 2072 1952) (Block.part data18_39 0 3006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2072 1952 (by decide +kernel)) (Block.ok.part holds18_39 0 3006 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_37 1169 2856) (Block.part data18_38 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1169 2856 (by decide +kernel)) (Block.ok.part holds18_38 0 2072 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 94 3930) (Block.part data18_37 0 1169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 94 3930 (by decide +kernel)) (Block.ok.part holds18_37 0 1169 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_34 3196 828) (Block.add data18_35 (Block.part data18_36 0 94)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3196 828 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 94 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_33 2108 1917) (Block.part data18_34 0 3196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2108 1917 (by decide +kernel)) (Block.ok.part holds18_34 0 3196 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_32 983 3041) (Block.part data18_33 0 2108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 983 3041 (by decide +kernel)) (Block.ok.part holds18_33 0 2108 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 94 3931) (Block.part data18_32 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 94 3931 (by decide +kernel)) (Block.ok.part holds18_32 0 983 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_29 3296 729) (Block.add data18_30 (Block.part data18_31 0 94)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3296 729 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 94 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_28 2306 1718) (Block.part data18_29 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 2306 1718 (by decide +kernel)) (Block.ok.part holds18_29 0 3296 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_27 1180 2845) (Block.part data18_28 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 1180 2845 (by decide +kernel)) (Block.ok.part holds18_28 0 2306 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 184 3841) (Block.part data18_27 0 1180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 184 3841 (by decide +kernel)) (Block.ok.part holds18_27 0 1180 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_24 3215 810) (Block.add data18_25 (Block.part data18_26 0 184)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3215 810 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 184 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_23 2151 1873) (Block.part data18_24 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2151 1873 (by decide +kernel)) (Block.ok.part holds18_24 0 3215 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_22 1072 2953) (Block.part data18_23 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1072 2953 (by decide +kernel)) (Block.ok.part holds18_23 0 2151 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 274 3750) (Block.part data18_22 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 274 3750 (by decide +kernel)) (Block.ok.part holds18_22 0 1072 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 3439 585) (Block.add data18_20 (Block.part data18_21 0 274)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3439 585 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 274 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 2400 1625) (Block.part data18_19 0 3439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2400 1625 (by decide +kernel)) (Block.ok.part holds18_19 0 3439 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 1454 2570) (Block.part data18_18 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1454 2570 (by decide +kernel)) (Block.ok.part holds18_18 0 2400 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 545 3480) (Block.part data18_17 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 545 3480 (by decide +kernel)) (Block.ok.part holds18_17 0 1454 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 3687 338) (Block.add data18_15 (Block.part data18_16 0 545)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3687 338 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 545 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 2854 1171) (Block.part data18_14 0 3687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2854 1171 (by decide +kernel)) (Block.ok.part holds18_14 0 3687 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2170 1854) (Block.part data18_13 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2170 1854 (by decide +kernel)) (Block.ok.part holds18_13 0 2854 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1654 2371) (Block.part data18_12 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1654 2371 (by decide +kernel)) (Block.ok.part holds18_12 0 2170 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 1040 2984) (Block.part data18_11 0 1654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1040 2984 (by decide +kernel)) (Block.ok.part holds18_11 0 1654 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 457 3568) (Block.part data18_10 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 457 3568 (by decide +kernel)) (Block.ok.part holds18_10 0 1040 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 3949 76) (Block.add data18_8 (Block.part data18_9 0 457)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3949 76 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 457 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3316 708) (Block.part data18_7 0 3949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3316 708 (by decide +kernel)) (Block.ok.part holds18_7 0 3949 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2834 1191) (Block.part data18_6 0 3316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2834 1191 (by decide +kernel)) (Block.ok.part holds18_6 0 3316 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2335 1689) (Block.part data18_5 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2335 1689 (by decide +kernel)) (Block.ok.part holds18_5 0 2834 (by decide +kernel)))
