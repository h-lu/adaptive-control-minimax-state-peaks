module

public import PeakReview.Proofs.Edge16S090.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,864 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_33 1240 2779) (Block.part data19_34 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1240 2779 (by decide +kernel)) (Block.ok.part holds19_34 0 2284 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_32 209 3811) (Block.part data19_33 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 209 3811 (by decide +kernel)) (Block.ok.part holds19_33 0 1240 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_30 3228 791) (Block.add data19_31 (Block.part data19_32 0 209)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3228 791 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 209 (by decide +kernel))))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_29 2221 1798) (Block.part data19_30 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2221 1798 (by decide +kernel)) (Block.ok.part holds19_30 0 3228 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_28 1228 2791) (Block.part data19_29 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1228 2791 (by decide +kernel)) (Block.ok.part holds19_29 0 2221 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_27 226 3794) (Block.part data19_28 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 226 3794 (by decide +kernel)) (Block.ok.part holds19_28 0 1228 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_25 3195 824) (Block.add data19_26 (Block.part data19_27 0 226)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3195 824 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 226 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_24 2201 1818) (Block.part data19_25 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2201 1818 (by decide +kernel)) (Block.ok.part holds19_25 0 3195 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_23 1209 2811) (Block.part data19_24 0 2201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1209 2811 (by decide +kernel)) (Block.ok.part holds19_24 0 2201 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_22 16 4003) (Block.part data19_23 0 1209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 16 4003 (by decide +kernel)) (Block.ok.part holds19_23 0 1209 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_20 2882 1137) (Block.add data19_21 (Block.part data19_22 0 16)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2882 1137 (by decide +kernel)) (Block.ok.add holds19_21 (Block.ok.part holds19_22 0 16 (by decide +kernel))))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_19 1819 2200) (Block.part data19_20 0 2882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1819 2200 (by decide +kernel)) (Block.ok.part holds19_20 0 2882 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_18 814 3206) (Block.part data19_19 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 814 3206 (by decide +kernel)) (Block.ok.part holds19_19 0 1819 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_16 3841 178) (Block.add data19_17 (Block.part data19_18 0 814)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3841 178 (by decide +kernel)) (Block.ok.add holds19_17 (Block.ok.part holds19_18 0 814 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 2693 1326) (Block.part data19_16 0 3841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2693 1326 (by decide +kernel)) (Block.ok.part holds19_16 0 3841 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_14 1560 2459) (Block.part data19_15 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1560 2459 (by decide +kernel)) (Block.ok.part holds19_15 0 2693 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_13 430 3590) (Block.part data19_14 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 430 3590 (by decide +kernel)) (Block.ok.part holds19_14 0 1560 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 3424 595) (Block.add data19_12 (Block.part data19_13 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3424 595 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 430 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_10 2367 1652) (Block.part data19_11 0 3424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2367 1652 (by decide +kernel)) (Block.ok.part holds19_11 0 3424 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_9 1262 2758) (Block.part data19_10 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1262 2758 (by decide +kernel)) (Block.ok.part holds19_10 0 2367 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_8 73 3946) (Block.part data19_9 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 73 3946 (by decide +kernel)) (Block.ok.part holds19_9 0 1262 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 2768 1251) (Block.add data19_7 (Block.part data19_8 0 73)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2768 1251 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 73 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 1528 2491) (Block.part data19_6 0 2768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1528 2491 (by decide +kernel)) (Block.ok.part holds19_6 0 2768 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 169 3851) (Block.part data19_5 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 169 3851 (by decide +kernel)) (Block.ok.part holds19_5 0 1528 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2847 1172) (Block.add data19_3 (Block.part data19_4 0 169)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2847 1172 (by decide +kernel)) (Block.ok.add holds19_3 (Block.ok.part holds19_4 0 169 (by decide +kernel))))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1442 2577) (Block.part data19_2 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1442 2577 (by decide +kernel)) (Block.ok.part holds19_2 0 2847 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1442 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_38 2908 1113) data18_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2908 1113 (by decide +kernel)) holds18_39)

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_37 1927 2094) (Block.part data18_38 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1927 2094 (by decide +kernel)) (Block.ok.part holds18_38 0 2908 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 825 3197) (Block.part data18_37 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 825 3197 (by decide +kernel)) (Block.ok.part holds18_37 0 1927 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 3725 296) (Block.add data18_35 (Block.part data18_36 0 825)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3725 296 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 825 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 2723 1298) (Block.part data18_34 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2723 1298 (by decide +kernel)) (Block.ok.part holds18_34 0 3725 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_32 1734 2288) (Block.part data18_33 0 2723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1734 2288 (by decide +kernel)) (Block.ok.part holds18_33 0 2723 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 804 3217) (Block.part data18_32 0 1734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 804 3217 (by decide +kernel)) (Block.ok.part holds18_32 0 1734 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 3812 210) (Block.add data18_30 (Block.part data18_31 0 804)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3812 210 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 804 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 2849 1172) (Block.part data18_29 0 3812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 2849 1172 (by decide +kernel)) (Block.ok.part holds18_29 0 3812 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 1819 2202) (Block.part data18_28 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 1819 2202 (by decide +kernel)) (Block.ok.part holds18_28 0 2849 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 735 3286) (Block.part data18_27 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 735 3286 (by decide +kernel)) (Block.ok.part holds18_27 0 1819 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 3753 268) (Block.add data18_25 (Block.part data18_26 0 735)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3753 268 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 735 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 2761 1260) (Block.part data18_24 0 3753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2761 1260 (by decide +kernel)) (Block.ok.part holds18_24 0 3753 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 1697 2324) (Block.part data18_23 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1697 2324 (by decide +kernel)) (Block.ok.part holds18_23 0 2761 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 616 3406) (Block.part data18_22 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 616 3406 (by decide +kernel)) (Block.ok.part holds18_22 0 1697 (by decide +kernel)))
