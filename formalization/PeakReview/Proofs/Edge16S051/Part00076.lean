module

public import PeakReview.Proofs.Edge16S051.Part00069

/-! Terminal root 16. The kernel checks every transition on 165,938 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 784 3242) (Block.part data18_8 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 784 3242 (by decide +kernel)) (Block.ok.part holds18_8 0 1562 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 3950 75) (Block.add data18_6 (Block.part data18_7 0 784)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3950 75 (by decide +kernel)) (Block.ok.add holds18_6 (Block.ok.part holds18_7 0 784 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3415 611) (Block.part data18_5 0 3950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3415 611 (by decide +kernel)) (Block.ok.part holds18_5 0 3950 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2719 1307) (Block.part data18_4 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2719 1307 (by decide +kernel)) (Block.ok.part holds18_4 0 3415 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1909 2116) (Block.part data18_3 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1909 2116 (by decide +kernel)) (Block.ok.part holds18_3 0 2719 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1048 2978) (Block.part data18_2 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1048 2978 (by decide +kernel)) (Block.ok.part holds18_2 0 1909 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1048 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_38 3035 943) data17_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3035 943 (by decide +kernel)) holds17_39)

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_37 1835 2143) (Block.part data17_38 0 3035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 1835 2143 (by decide +kernel)) (Block.ok.part holds17_38 0 3035 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_36 646 3332) (Block.part data17_37 0 1835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 646 3332 (by decide +kernel)) (Block.ok.part holds17_37 0 1835 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_34 3259 719) (Block.add data17_35 (Block.part data17_36 0 646)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 3259 719 (by decide +kernel)) (Block.ok.add holds17_35 (Block.ok.part holds17_36 0 646 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_33 1938 2040) (Block.part data17_34 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 1938 2040 (by decide +kernel)) (Block.ok.part holds17_34 0 3259 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_32 667 3311) (Block.part data17_33 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 667 3311 (by decide +kernel)) (Block.ok.part holds17_33 0 1938 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 3319 659) (Block.add data17_31 (Block.part data17_32 0 667)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3319 659 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 667 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_29 1817 2162) (Block.part data17_30 0 3319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1817 2162 (by decide +kernel)) (Block.ok.part holds17_30 0 3319 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_28 291 3687) (Block.part data17_29 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 291 3687 (by decide +kernel)) (Block.ok.part holds17_29 0 1817 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 2811 1167) (Block.add data17_27 (Block.part data17_28 0 291)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2811 1167 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 291 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 1281 2697) (Block.part data17_26 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1281 2697 (by decide +kernel)) (Block.ok.part holds17_26 0 2811 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 3724 254) (Block.add data17_24 (Block.part data17_25 0 1281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3724 254 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 1281 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 2252 1726) (Block.part data17_23 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2252 1726 (by decide +kernel)) (Block.ok.part holds17_23 0 3724 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 757 3221) (Block.part data17_22 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 757 3221 (by decide +kernel)) (Block.ok.part holds17_22 0 2252 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 3186 793) (Block.add data17_20 (Block.part data17_21 0 757)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3186 793 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 757 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1635 2343) (Block.part data17_19 0 3186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1635 2343 (by decide +kernel)) (Block.ok.part holds17_19 0 3186 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 166 3812) (Block.part data17_18 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 166 3812 (by decide +kernel)) (Block.ok.part holds17_18 0 1635 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2864 1114) (Block.add data17_16 (Block.part data17_17 0 166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2864 1114 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 166 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1520 2458) (Block.part data17_15 0 2864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1520 2458 (by decide +kernel)) (Block.ok.part holds17_15 0 2864 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 133 3845) (Block.part data17_14 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 133 3845 (by decide +kernel)) (Block.ok.part holds17_14 0 1520 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2757 1221) (Block.add data17_12 (Block.part data17_13 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2757 1221 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 133 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1516 2462) (Block.part data17_11 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1516 2462 (by decide +kernel)) (Block.ok.part holds17_11 0 2757 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 227 3752) (Block.part data17_10 0 1516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 227 3752 (by decide +kernel)) (Block.ok.part holds17_10 0 1516 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3089 889) (Block.add data17_8 (Block.part data17_9 0 227)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3089 889 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 227 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1947 2031) (Block.part data17_7 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1947 2031 (by decide +kernel)) (Block.ok.part holds17_7 0 3089 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 696 3282) (Block.part data17_6 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 696 3282 (by decide +kernel)) (Block.ok.part holds17_6 0 1947 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3630 348) (Block.add data17_4 (Block.part data17_5 0 696)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3630 348 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 696 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2631 1347) (Block.part data17_3 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2631 1347 (by decide +kernel)) (Block.ok.part holds17_3 0 3630 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1346 2632) (Block.part data17_2 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1346 2632 (by decide +kernel)) (Block.ok.part holds17_2 0 2631 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1346 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_28 2948 1001) data16_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2948 1001 (by decide +kernel)) holds16_29)

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_27 1725 2224) (Block.part data16_28 0 2948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1725 2224 (by decide +kernel)) (Block.ok.part holds16_28 0 2948 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_26 407 3541) (Block.part data16_27 0 1725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 407 3541 (by decide +kernel)) (Block.ok.part holds16_27 0 1725 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 2966 983) (Block.add data16_25 (Block.part data16_26 0 407)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2966 983 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 407 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_23 1394 2555) (Block.part data16_24 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1394 2555 (by decide +kernel)) (Block.ok.part holds16_24 0 2966 (by decide +kernel)))
