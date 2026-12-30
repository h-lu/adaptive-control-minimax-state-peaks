module

public import PeakReview.Proofs.Edge16S026.Part00076

/-! Terminal root 16. The kernel checks every transition on 168,475 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1063 2911) (Block.part data18_2 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1063 2911 (by decide +kernel)) (Block.ok.part holds18_2 0 2093 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1063 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_38 2575 1423) data17_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 2575 1423 (by decide +kernel)) holds17_39)

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_37 1003 2995) (Block.part data17_38 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 1003 2995 (by decide +kernel)) (Block.ok.part holds17_38 0 2575 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_35 3495 503) (Block.add data17_36 (Block.part data17_37 0 1003)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3495 503 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 1003 (by decide +kernel))))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_34 1834 2165) (Block.part data17_35 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1834 2165 (by decide +kernel)) (Block.ok.part holds17_35 0 3495 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_33 124 3874) (Block.part data17_34 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 124 3874 (by decide +kernel)) (Block.ok.part holds17_34 0 1834 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 2279 1719) (Block.add data17_32 (Block.part data17_33 0 124)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2279 1719 (by decide +kernel)) (Block.ok.add holds17_32 (Block.ok.part holds17_33 0 124 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 616 3382) (Block.part data17_31 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 616 3382 (by decide +kernel)) (Block.ok.part holds17_31 0 2279 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 2929 1069) (Block.add data17_29 (Block.part data17_30 0 616)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2929 1069 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 616 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 1308 2690) (Block.part data17_28 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1308 2690 (by decide +kernel)) (Block.ok.part holds17_28 0 2929 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 3732 266) (Block.add data17_26 (Block.part data17_27 0 1308)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3732 266 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 1308 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2169 1830) (Block.part data17_25 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2169 1830 (by decide +kernel)) (Block.ok.part holds17_25 0 3732 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 612 3386) (Block.part data17_24 0 2169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 612 3386 (by decide +kernel)) (Block.ok.part holds17_24 0 2169 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 3184 814) (Block.add data17_22 (Block.part data17_23 0 612)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3184 814 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 612 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 1763 2235) (Block.part data17_21 0 3184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1763 2235 (by decide +kernel)) (Block.ok.part holds17_21 0 3184 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 440 3559) (Block.part data17_20 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 440 3559 (by decide +kernel)) (Block.ok.part holds17_20 0 1763 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 3026 972) (Block.add data17_18 (Block.part data17_19 0 440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3026 972 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 440 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 1762 2236) (Block.part data17_17 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1762 2236 (by decide +kernel)) (Block.ok.part holds17_17 0 3026 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 610 3388) (Block.part data17_16 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 610 3388 (by decide +kernel)) (Block.ok.part holds17_16 0 1762 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 3562 436) (Block.add data17_14 (Block.part data17_15 0 610)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3562 436 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 610 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 2513 1485) (Block.part data17_13 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2513 1485 (by decide +kernel)) (Block.ok.part holds17_13 0 3562 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 1409 2589) (Block.part data17_12 0 2513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1409 2589 (by decide +kernel)) (Block.ok.part holds17_12 0 2513 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 336 3662) (Block.part data17_11 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 336 3662 (by decide +kernel)) (Block.ok.part holds17_11 0 1409 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3264 734) (Block.add data17_9 (Block.part data17_10 0 336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3264 734 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 336 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2140 1858) (Block.part data17_8 0 3264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2140 1858 (by decide +kernel)) (Block.ok.part holds17_8 0 3264 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1089 2909) (Block.part data17_7 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1089 2909 (by decide +kernel)) (Block.ok.part holds17_7 0 2140 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 133 3865) (Block.part data17_6 0 1089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 133 3865 (by decide +kernel)) (Block.ok.part holds17_6 0 1089 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3161 837) (Block.add data17_4 (Block.part data17_5 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3161 837 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 133 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2117 1881) (Block.part data17_3 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2117 1881 (by decide +kernel)) (Block.ok.part holds17_3 0 3161 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1112 2886) (Block.part data17_2 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1112 2886 (by decide +kernel)) (Block.ok.part holds17_2 0 2117 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1112 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_28 2114 1898) data16_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2114 1898 (by decide +kernel)) holds16_29)

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 121 3892) (Block.part data16_28 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 121 3892 (by decide +kernel)) (Block.ok.part holds16_28 0 2114 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_25 2137 1876) (Block.add data16_26 (Block.part data16_27 0 121)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2137 1876 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 121 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 47 3965) (Block.part data16_25 0 2137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 47 3965 (by decide +kernel)) (Block.ok.part holds16_25 0 2137 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 2088 1924) (Block.add data16_23 (Block.part data16_24 0 47)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 2088 1924 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 47 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 83 3930) (Block.part data16_22 0 2088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 83 3930 (by decide +kernel)) (Block.ok.part holds16_22 0 2088 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 2120 1893) (Block.add data16_20 (Block.part data16_21 0 83)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2120 1893 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 83 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 133 3879) (Block.part data16_19 0 2120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 133 3879 (by decide +kernel)) (Block.ok.part holds16_19 0 2120 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 2341 1671) (Block.add data16_17 (Block.part data16_18 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2341 1671 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 133 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 618 3395) (Block.part data16_16 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 618 3395 (by decide +kernel)) (Block.ok.part holds16_16 0 2341 (by decide +kernel)))
