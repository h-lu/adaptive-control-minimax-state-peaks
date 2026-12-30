module

public import PeakReview.Proofs.Edge16S029.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,420 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_0 2927 1024) (Block.part Edge16S029S001.data0_1 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_0 2927 1024 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_1 0 3452 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_12 2497 1455) (Block.part Edge16S029S001.data0_0 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_12 2497 1455 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_0 0 2927 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_11 2127 1824) (Block.part Edge16S029S000.data0_12 0 2497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_11 2127 1824 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_12 0 2497 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_10 1497 2454) (Block.part Edge16S029S000.data0_11 0 2127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_10 1497 2454 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_11 0 2127 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_9 1395 2557) (Block.part Edge16S029S000.data0_10 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_9 1395 2557 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_10 0 1497 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_8 1230 2721) (Block.part Edge16S029S000.data0_9 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_8 1230 2721 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_9 0 1395 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_7 1263 2688) (Block.part Edge16S029S000.data0_8 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_7 1263 2688 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_8 0 1230 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_6 1363 2589) (Block.part Edge16S029S000.data0_7 0 1263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_6 1363 2589 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_7 0 1263 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_5 1670 2281) (Block.part Edge16S029S000.data0_6 0 1363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_5 1670 2281 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_6 0 1363 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_4 2159 1792) (Block.part Edge16S029S000.data0_5 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_4 2159 1792 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_5 0 1670 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_3 2594 1358) (Block.part Edge16S029S000.data0_4 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_3 2594 1358 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_4 0 2159 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_2 2995 956) (Block.part Edge16S029S000.data0_3 0 2594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_2 2995 956 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_3 0 2594 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_1 3380 571) (Block.part Edge16S029S000.data0_2 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_1 3380 571 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_2 0 2995 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S000.data0_0 3536 415) (Block.part Edge16S029S000.data0_1 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S000.holds0_0 3536 415 (by decide +kernel)) (Block.ok.part Edge16S029S000.holds0_1 0 3380 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part Edge16S029S000.data0_0 0 3536)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S029S000.holds0_0 0 3536 (by decide +kernel))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.part data24_56 176 3794)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_56 176 3794 (by decide +kernel))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_55 226 3743) (Block.part data24_56 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_55 226 3743 (by decide +kernel)) (Block.ok.part holds24_56 0 176 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_54 120 3849) (Block.part data24_55 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_54 120 3849 (by decide +kernel)) (Block.ok.part holds24_55 0 226 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_52 3933 37) (Block.add data24_53 (Block.part data24_54 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_52 3933 37 (by decide +kernel)) (Block.ok.add holds24_53 (Block.ok.part holds24_54 0 120 (by decide +kernel))))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_51 3849 120) (Block.part data24_52 0 3933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 3849 120 (by decide +kernel)) (Block.ok.part holds24_52 0 3933 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_50 3960 9) (Block.part data24_51 0 3849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_50 3960 9 (by decide +kernel)) (Block.ok.part holds24_51 0 3849 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_49 3910 59) (Block.part data24_50 0 3960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_49 3910 59 (by decide +kernel)) (Block.ok.part holds24_50 0 3960 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_48 3613 357) (Block.part data24_49 0 3910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 3613 357 (by decide +kernel)) (Block.ok.part holds24_49 0 3910 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_47 3253 716) (Block.part data24_48 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 3253 716 (by decide +kernel)) (Block.ok.part holds24_48 0 3613 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_46 2856 1113) (Block.part data24_47 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 2856 1113 (by decide +kernel)) (Block.ok.part holds24_47 0 3253 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_45 2648 1321) (Block.part data24_46 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_45 2648 1321 (by decide +kernel)) (Block.ok.part holds24_46 0 2856 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_44 2566 1404) (Block.part data24_45 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 2566 1404 (by decide +kernel)) (Block.ok.part holds24_45 0 2648 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_43 2372 1597) (Block.part data24_44 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 2372 1597 (by decide +kernel)) (Block.ok.part holds24_44 0 2566 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_42 2051 1918) (Block.part data24_43 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 2051 1918 (by decide +kernel)) (Block.ok.part holds24_43 0 2372 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_41 1808 2161) (Block.part data24_42 0 2051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 1808 2161 (by decide +kernel)) (Block.ok.part holds24_42 0 2051 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_40 1497 2473) (Block.part data24_41 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 1497 2473 (by decide +kernel)) (Block.ok.part holds24_41 0 1808 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 1176 2793) (Block.part data24_40 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 1176 2793 (by decide +kernel)) (Block.ok.part holds24_40 0 1497 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_38 843 3126) (Block.part data24_39 0 1176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 843 3126 (by decide +kernel)) (Block.ok.part holds24_39 0 1176 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_37 464 3505) (Block.part data24_38 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 464 3505 (by decide +kernel)) (Block.ok.part holds24_38 0 843 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_36 140 3830) (Block.part data24_37 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 140 3830 (by decide +kernel)) (Block.ok.part holds24_37 0 464 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_34 3762 207) (Block.add data24_35 (Block.part data24_36 0 140)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 3762 207 (by decide +kernel)) (Block.ok.add holds24_35 (Block.ok.part holds24_36 0 140 (by decide +kernel))))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_33 3311 658) (Block.part data24_34 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 3311 658 (by decide +kernel)) (Block.ok.part holds24_34 0 3762 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_32 2822 1148) (Block.part data24_33 0 3311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2822 1148 (by decide +kernel)) (Block.ok.part holds24_33 0 3311 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_31 2296 1673) (Block.part data24_32 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 2296 1673 (by decide +kernel)) (Block.ok.part holds24_32 0 2822 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_30 1938 2031) (Block.part data24_31 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 1938 2031 (by decide +kernel)) (Block.ok.part holds24_31 0 2296 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_29 1419 2550) (Block.part data24_30 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 1419 2550 (by decide +kernel)) (Block.ok.part holds24_30 0 1938 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_28 726 3244) (Block.part data24_29 0 1419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 726 3244 (by decide +kernel)) (Block.ok.part holds24_29 0 1419 (by decide +kernel)))
