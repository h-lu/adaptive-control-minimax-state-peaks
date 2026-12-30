module

public import PeakReview.Proofs.Edge16S106.Part00083

/-! Terminal root 16. The kernel checks every transition on 166,327 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1731 2252) (Block.part data18_17 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1731 2252 (by decide +kernel)) (Block.ok.part holds18_17 0 2958 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 439 3544) (Block.part data18_16 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 439 3544 (by decide +kernel)) (Block.ok.part holds18_16 0 1731 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3402 581) (Block.add data18_14 (Block.part data18_15 0 439)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3402 581 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 439 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2171 1812) (Block.part data18_13 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2171 1812 (by decide +kernel)) (Block.ok.part holds18_13 0 3402 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 954 3029) (Block.part data18_12 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 954 3029 (by decide +kernel)) (Block.ok.part holds18_12 0 2171 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3800 182) (Block.add data18_10 (Block.part data18_11 0 954)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3800 182 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 954 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2818 1165) (Block.part data18_9 0 3800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2818 1165 (by decide +kernel)) (Block.ok.part holds18_9 0 3800 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1704 2279) (Block.part data18_8 0 2818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1704 2279 (by decide +kernel)) (Block.ok.part holds18_8 0 2818 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 874 3109) (Block.part data18_7 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 874 3109 (by decide +kernel)) (Block.ok.part holds18_7 0 1704 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 98 3885) (Block.part data18_6 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 98 3885 (by decide +kernel)) (Block.ok.part holds18_6 0 874 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3186 797) (Block.add data18_4 (Block.part data18_5 0 98)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3186 797 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 98 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2168 1815) (Block.part data18_3 0 3186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2168 1815 (by decide +kernel)) (Block.ok.part holds18_3 0 3186 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1230 2753) (Block.part data18_2 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1230 2753 (by decide +kernel)) (Block.ok.part holds18_2 0 2168 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1230 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_28 1980 1936) data17_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1980 1936 (by decide +kernel)) holds17_29)

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_26 3845 71) (Block.add data17_27 (Block.part data17_28 0 1980)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3845 71 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 1980 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_25 1742 2174) (Block.part data17_26 0 3845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1742 2174 (by decide +kernel)) (Block.ok.part holds17_26 0 3845 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_23 3560 356) (Block.add data17_24 (Block.part data17_25 0 1742)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3560 356 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 1742 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_22 1434 2483) (Block.part data17_23 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1434 2483 (by decide +kernel)) (Block.ok.part holds17_23 0 3560 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_20 3307 609) (Block.add data17_21 (Block.part data17_22 0 1434)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3307 609 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 1434 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_19 1178 2739) (Block.part data17_20 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1178 2739 (by decide +kernel)) (Block.ok.part holds17_20 0 3307 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_17 3127 790) (Block.add data17_18 (Block.part data17_19 0 1178)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3127 790 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 1178 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_16 1081 2835) (Block.part data17_17 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1081 2835 (by decide +kernel)) (Block.ok.part holds17_17 0 3127 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_14 2845 1072) (Block.add data17_15 (Block.part data17_16 0 1081)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2845 1072 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 1081 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_13 876 3040) (Block.part data17_14 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 876 3040 (by decide +kernel)) (Block.ok.part holds17_14 0 2845 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 2808 1108) (Block.add data17_12 (Block.part data17_13 0 876)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2808 1108 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 876 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_10 875 3041) (Block.part data17_11 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 875 3041 (by decide +kernel)) (Block.ok.part holds17_11 0 2808 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 2772 1144) (Block.add data17_9 (Block.part data17_10 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2772 1144 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 875 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_7 889 3028) (Block.part data17_8 0 2772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 889 3028 (by decide +kernel)) (Block.ok.part holds17_8 0 2772 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 3031 885) (Block.add data17_6 (Block.part data17_7 0 889)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3031 885 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 889 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 1285 2632) (Block.part data17_5 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1285 2632 (by decide +kernel)) (Block.ok.part holds17_5 0 3031 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3434 483) (Block.add data17_3 (Block.part data17_4 0 1285)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3434 483 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 1285 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1718 2198) (Block.part data17_2 0 3434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1718 2198 (by decide +kernel)) (Block.ok.part holds17_2 0 3434 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1718 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2621 1388) data16_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2621 1388 (by decide +kernel)) holds16_19)

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 1054 2955) (Block.part data16_18 0 2621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1054 2955 (by decide +kernel)) (Block.ok.part holds16_18 0 2621 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3355 654) (Block.add data16_16 (Block.part data16_17 0 1054)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3355 654 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 1054 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1516 2493) (Block.part data16_15 0 3355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1516 2493 (by decide +kernel)) (Block.ok.part holds16_15 0 3355 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3751 258) (Block.add data16_13 (Block.part data16_14 0 1516)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3751 258 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1516 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1903 2106) (Block.part data16_12 0 3751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1903 2106 (by decide +kernel)) (Block.ok.part holds16_12 0 3751 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 46 3963) (Block.part data16_11 0 1903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 46 3963 (by decide +kernel)) (Block.ok.part holds16_11 0 1903 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2237 1772) (Block.add data16_9 (Block.part data16_10 0 46)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2237 1772 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 46 (by decide +kernel))))
