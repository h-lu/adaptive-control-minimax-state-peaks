module

public import PeakReview.Proofs.Edge20S002.Part00034

/-! Terminal root 20. The kernel checks every transition on 167,368 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_17 460 3543) (Block.part data15_18 0 859))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 460 3543 (by decide +kernel)) (Block.ok.part holds15_18 0 859 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_15 3975 28) (Block.add data15_16 (Block.part data15_17 0 460)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3975 28 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 460 (by decide +kernel))))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_14 3509 494) (Block.part data15_15 0 3975))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3509 494 (by decide +kernel)) (Block.ok.part holds15_15 0 3975 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_13 2899 1104) (Block.part data15_14 0 3509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2899 1104 (by decide +kernel)) (Block.ok.part holds15_14 0 3509 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_12 2090 1913) (Block.part data15_13 0 2899))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2090 1913 (by decide +kernel)) (Block.ok.part holds15_13 0 2899 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 1277 2726) (Block.part data15_12 0 2090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1277 2726 (by decide +kernel)) (Block.ok.part holds15_12 0 2090 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 501 3502) (Block.part data15_11 0 1277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 501 3502 (by decide +kernel)) (Block.ok.part holds15_11 0 1277 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_8 3903 100) (Block.add data15_9 (Block.part data15_10 0 501)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3903 100 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 501 (by decide +kernel))))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_7 3371 632) (Block.part data15_8 0 3903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3371 632 (by decide +kernel)) (Block.ok.part holds15_8 0 3903 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 2905 1098) (Block.part data15_7 0 3371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2905 1098 (by decide +kernel)) (Block.ok.part holds15_7 0 3371 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2300 1703) (Block.part data15_6 0 2905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2300 1703 (by decide +kernel)) (Block.ok.part holds15_6 0 2905 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1624 2379) (Block.part data15_5 0 2300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1624 2379 (by decide +kernel)) (Block.ok.part holds15_5 0 2300 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1064 2939) (Block.part data15_4 0 1624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1064 2939 (by decide +kernel)) (Block.ok.part holds15_4 0 1624 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 627 3376) (Block.part data15_3 0 1064))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 627 3376 (by decide +kernel)) (Block.ok.part holds15_3 0 1064 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 285 3718) (Block.part data15_2 0 627))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 285 3718 (by decide +kernel)) (Block.ok.part holds15_2 0 627 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 285 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_26 3276 710) data14_27)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 3276 710 (by decide +kernel)) holds14_27)

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_25 2291 1695) (Block.part data14_26 0 3276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 2291 1695 (by decide +kernel)) (Block.ok.part holds14_26 0 3276 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_24 1330 2655) (Block.part data14_25 0 2291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 1330 2655 (by decide +kernel)) (Block.ok.part holds14_25 0 2291 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_23 435 3551) (Block.part data14_24 0 1330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 435 3551 (by decide +kernel)) (Block.ok.part holds14_24 0 1330 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_21 3589 396) (Block.add data14_22 (Block.part data14_23 0 435)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3589 396 (by decide +kernel)) (Block.ok.add holds14_22 (Block.ok.part holds14_23 0 435 (by decide +kernel))))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_20 2720 1266) (Block.part data14_21 0 3589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2720 1266 (by decide +kernel)) (Block.ok.part holds14_21 0 3589 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 1786 2200) (Block.part data14_20 0 2720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 1786 2200 (by decide +kernel)) (Block.ok.part holds14_20 0 2720 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 909 3077) (Block.part data14_19 0 1786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 909 3077 (by decide +kernel)) (Block.ok.part holds14_19 0 1786 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_16 3977 9) (Block.add data14_17 (Block.part data14_18 0 909)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3977 9 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 909 (by decide +kernel))))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 3133 853) (Block.part data14_16 0 3977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 3133 853 (by decide +kernel)) (Block.ok.part holds14_16 0 3977 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 2310 1675) (Block.part data14_15 0 3133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 2310 1675 (by decide +kernel)) (Block.ok.part holds14_15 0 3133 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 1514 2472) (Block.part data14_14 0 2310))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1514 2472 (by decide +kernel)) (Block.ok.part holds14_14 0 2310 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 646 3340) (Block.part data14_13 0 1514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 646 3340 (by decide +kernel)) (Block.ok.part holds14_13 0 1514 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3714 271) (Block.add data14_11 (Block.part data14_12 0 646)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3714 271 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 646 (by decide +kernel))))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2680 1306) (Block.part data14_10 0 3714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2680 1306 (by decide +kernel)) (Block.ok.part holds14_10 0 3714 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1648 2338) (Block.part data14_9 0 2680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1648 2338 (by decide +kernel)) (Block.ok.part holds14_9 0 2680 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 797 3188) (Block.part data14_8 0 1648))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 797 3188 (by decide +kernel)) (Block.ok.part holds14_8 0 1648 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 59 3927) (Block.part data14_7 0 797))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 59 3927 (by decide +kernel)) (Block.ok.part holds14_7 0 797 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3138 848) (Block.add data14_5 (Block.part data14_6 0 59)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3138 848 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 59 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2348 1637) (Block.part data14_4 0 3138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2348 1637 (by decide +kernel)) (Block.ok.part holds14_4 0 3138 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1479 2507) (Block.part data14_3 0 2348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1479 2507 (by decide +kernel)) (Block.ok.part holds14_3 0 2348 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 687 3299) (Block.part data14_2 0 1479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 687 3299 (by decide +kernel)) (Block.ok.part holds14_2 0 1479 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 687))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 687 (by decide +kernel)))

theorem holds12_19 : Block.ok 20 data12_19 :=
  Block.pass (b := (Block.add (Block.part data13_21 3535 468) data13_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_21 3535 468 (by decide +kernel)) holds13_22)

theorem holds12_18 : Block.ok 20 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_20 2932 1071) (Block.part data13_21 0 3535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 2932 1071 (by decide +kernel)) (Block.ok.part holds13_21 0 3535 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_19 2360 1643) (Block.part data13_20 0 2932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 2360 1643 (by decide +kernel)) (Block.ok.part holds13_20 0 2932 (by decide +kernel)))
