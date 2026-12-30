module

public import PeakReview.Proofs.Edge16S075.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,687 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1052 2960) (Block.part data18_13 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1052 2960 (by decide +kernel)) (Block.ok.part holds18_13 0 1866 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 120 3892) (Block.part data18_12 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 120 3892 (by decide +kernel)) (Block.ok.part holds18_12 0 1052 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3112 900) (Block.add data18_10 (Block.part data18_11 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3112 900 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 120 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2250 1762) (Block.part data18_9 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2250 1762 (by decide +kernel)) (Block.ok.part holds18_9 0 3112 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1357 2654) (Block.part data18_8 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1357 2654 (by decide +kernel)) (Block.ok.part holds18_8 0 2250 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 343 3669) (Block.part data18_7 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 343 3669 (by decide +kernel)) (Block.ok.part holds18_7 0 1357 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3284 728) (Block.add data18_5 (Block.part data18_6 0 343)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3284 728 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 343 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2348 1664) (Block.part data18_4 0 3284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2348 1664 (by decide +kernel)) (Block.ok.part holds18_4 0 3284 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1474 2538) (Block.part data18_3 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1474 2538 (by decide +kernel)) (Block.ok.part holds18_3 0 2348 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 716 3296) (Block.part data18_2 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 716 3296 (by decide +kernel)) (Block.ok.part holds18_2 0 1474 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 716 (by decide +kernel)))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_46 2529 1447) data17_47)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 2529 1447 (by decide +kernel)) holds17_47)

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_45 926 3050) (Block.part data17_46 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 926 3050 (by decide +kernel)) (Block.ok.part holds17_46 0 2529 (by decide +kernel)))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_43 3630 346) (Block.add data17_44 (Block.part data17_45 0 926)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 3630 346 (by decide +kernel)) (Block.ok.add holds17_44 (Block.ok.part holds17_45 0 926 (by decide +kernel))))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_42 2282 1694) (Block.part data17_43 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 2282 1694 (by decide +kernel)) (Block.ok.part holds17_43 0 3630 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_41 774 3202) (Block.part data17_42 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 774 3202 (by decide +kernel)) (Block.ok.part holds17_42 0 2282 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_39 3367 609) (Block.add data17_40 (Block.part data17_41 0 774)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 3367 609 (by decide +kernel)) (Block.ok.add holds17_40 (Block.ok.part holds17_41 0 774 (by decide +kernel))))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_38 1998 1978) (Block.part data17_39 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1998 1978 (by decide +kernel)) (Block.ok.part holds17_39 0 3367 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_37 641 3335) (Block.part data17_38 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 641 3335 (by decide +kernel)) (Block.ok.part holds17_38 0 1998 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_35 3240 736) (Block.add data17_36 (Block.part data17_37 0 641)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3240 736 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 641 (by decide +kernel))))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_34 1967 2009) (Block.part data17_35 0 3240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1967 2009 (by decide +kernel)) (Block.ok.part holds17_35 0 3240 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_33 742 3234) (Block.part data17_34 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 742 3234 (by decide +kernel)) (Block.ok.part holds17_34 0 1967 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_31 3401 575) (Block.add data17_32 (Block.part data17_33 0 742)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 3401 575 (by decide +kernel)) (Block.ok.add holds17_32 (Block.ok.part holds17_33 0 742 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_30 2182 1794) (Block.part data17_31 0 3401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2182 1794 (by decide +kernel)) (Block.ok.part holds17_31 0 3401 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_29 968 3008) (Block.part data17_30 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 968 3008 (by decide +kernel)) (Block.ok.part holds17_30 0 2182 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_27 3716 260) (Block.add data17_28 (Block.part data17_29 0 968)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3716 260 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 968 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_26 2566 1410) (Block.part data17_27 0 3716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2566 1410 (by decide +kernel)) (Block.ok.part holds17_27 0 3716 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_25 1460 2516) (Block.part data17_26 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1460 2516 (by decide +kernel)) (Block.ok.part holds17_26 0 2566 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_24 298 3677) (Block.part data17_25 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 298 3677 (by decide +kernel)) (Block.ok.part holds17_25 0 1460 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_22 3403 573) (Block.add data17_23 (Block.part data17_24 0 298)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3403 573 (by decide +kernel)) (Block.ok.add holds17_23 (Block.ok.part holds17_24 0 298 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_21 2483 1493) (Block.part data17_22 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2483 1493 (by decide +kernel)) (Block.ok.part holds17_22 0 3403 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 1467 2509) (Block.part data17_21 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1467 2509 (by decide +kernel)) (Block.ok.part holds17_21 0 2483 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 479 3497) (Block.part data17_20 0 1467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 479 3497 (by decide +kernel)) (Block.ok.part holds17_20 0 1467 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_17 3620 356) (Block.add data17_18 (Block.part data17_19 0 479)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3620 356 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 479 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 2785 1191) (Block.part data17_17 0 3620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2785 1191 (by decide +kernel)) (Block.ok.part holds17_17 0 3620 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 1937 2039) (Block.part data17_16 0 2785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1937 2039 (by decide +kernel)) (Block.ok.part holds17_16 0 2785 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 1184 2792) (Block.part data17_15 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1184 2792 (by decide +kernel)) (Block.ok.part holds17_15 0 1937 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 492 3484) (Block.part data17_14 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 492 3484 (by decide +kernel)) (Block.ok.part holds17_14 0 1184 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 3647 329) (Block.add data17_12 (Block.part data17_13 0 492)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3647 329 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 492 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 2854 1122) (Block.part data17_11 0 3647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2854 1122 (by decide +kernel)) (Block.ok.part holds17_11 0 3647 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 2149 1827) (Block.part data17_10 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2149 1827 (by decide +kernel)) (Block.ok.part holds17_10 0 2854 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 1380 2596) (Block.part data17_9 0 2149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1380 2596 (by decide +kernel)) (Block.ok.part holds17_9 0 2149 (by decide +kernel)))
