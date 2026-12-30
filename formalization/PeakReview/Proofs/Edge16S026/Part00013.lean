module

public import PeakReview.Proofs.Edge16S026.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,084 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_5 3497 233) (Block.add Edge16S026S001.data0_6 (Block.part Edge16S026S001.data0_7 0 728)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_5 3497 233 (by decide +kernel)) (Block.ok.add Edge16S026S001.holds0_6 (Block.ok.part Edge16S026S001.holds0_7 0 728 (by decide +kernel))))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_4 2738 993) (Block.part Edge16S026S001.data0_5 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_4 2738 993 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_5 0 3497 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_3 1954 1776) (Block.part Edge16S026S001.data0_4 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_3 1954 1776 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_4 0 2738 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_2 1148 2583) (Block.part Edge16S026S001.data0_3 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_2 1148 2583 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_3 0 1954 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_1 264 3466) (Block.part Edge16S026S001.data0_2 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_1 264 3466 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_2 0 1148 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_11 2925 806) (Block.add Edge16S026S001.data0_0 (Block.part Edge16S026S001.data0_1 0 264)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_11 2925 806 (by decide +kernel)) (Block.ok.add Edge16S026S001.holds0_0 (Block.ok.part Edge16S026S001.holds0_1 0 264 (by decide +kernel))))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_10 1972 1758) (Block.part Edge16S026S000.data0_11 0 2925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_10 1972 1758 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_11 0 2925 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_9 1439 2291) (Block.part Edge16S026S000.data0_10 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_9 1439 2291 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_10 0 1972 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_8 1234 2497) (Block.part Edge16S026S000.data0_9 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_8 1234 2497 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_9 0 1439 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_7 1100 2630) (Block.part Edge16S026S000.data0_8 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_7 1100 2630 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_8 0 1234 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_6 778 2952) (Block.part Edge16S026S000.data0_7 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_6 778 2952 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_7 0 1100 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_5 441 3290) (Block.part Edge16S026S000.data0_6 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_5 441 3290 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_6 0 778 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_4 181 3549) (Block.part Edge16S026S000.data0_5 0 441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_4 181 3549 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_5 0 441 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_2 3630 101) (Block.add Edge16S026S000.data0_3 (Block.part Edge16S026S000.data0_4 0 181)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_2 3630 101 (by decide +kernel)) (Block.ok.add Edge16S026S000.holds0_3 (Block.ok.part Edge16S026S000.holds0_4 0 181 (by decide +kernel))))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_1 3445 285) (Block.part Edge16S026S000.data0_2 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_1 3445 285 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_2 0 3630 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S000.data0_0 3535 195) (Block.part Edge16S026S000.data0_1 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S000.holds0_0 3535 195 (by decide +kernel)) (Block.ok.part Edge16S026S000.holds0_1 0 3445 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part Edge16S026S000.data0_0 0 3535)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S026S000.holds0_0 0 3535 (by decide +kernel))

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.part data24_58 3 3978)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_58 3 3978 (by decide +kernel))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part data24_56 3794 186) (Block.add data24_57 (Block.part data24_58 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_56 3794 186 (by decide +kernel)) (Block.ok.add holds24_57 (Block.ok.part holds24_58 0 3 (by decide +kernel))))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part data24_55 3698 282) (Block.part data24_56 0 3794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_55 3698 282 (by decide +kernel)) (Block.ok.part holds24_56 0 3794 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_54 3361 619) (Block.part data24_55 0 3698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_54 3361 619 (by decide +kernel)) (Block.ok.part holds24_55 0 3698 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_53 3013 967) (Block.part data24_54 0 3361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_53 3013 967 (by decide +kernel)) (Block.ok.part holds24_54 0 3361 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_52 2693 1287) (Block.part data24_53 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_52 2693 1287 (by decide +kernel)) (Block.ok.part holds24_53 0 3013 (by decide +kernel)))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_51 2378 1602) (Block.part data24_52 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 2378 1602 (by decide +kernel)) (Block.ok.part holds24_52 0 2693 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_50 2211 1769) (Block.part data24_51 0 2378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_50 2211 1769 (by decide +kernel)) (Block.ok.part holds24_51 0 2378 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_49 1993 1988) (Block.part data24_50 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_49 1993 1988 (by decide +kernel)) (Block.ok.part holds24_50 0 2211 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_48 1714 2266) (Block.part data24_49 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 1714 2266 (by decide +kernel)) (Block.ok.part holds24_49 0 1993 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_47 1389 2591) (Block.part data24_48 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 1389 2591 (by decide +kernel)) (Block.ok.part holds24_48 0 1714 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_46 961 3019) (Block.part data24_47 0 1389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 961 3019 (by decide +kernel)) (Block.ok.part holds24_47 0 1389 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_45 630 3350) (Block.part data24_46 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_45 630 3350 (by decide +kernel)) (Block.ok.part holds24_46 0 961 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_44 362 3618) (Block.part data24_45 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 362 3618 (by decide +kernel)) (Block.ok.part holds24_45 0 630 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_43 237 3743) (Block.part data24_44 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 237 3743 (by decide +kernel)) (Block.ok.part holds24_44 0 362 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_41 3906 74) (Block.add data24_42 (Block.part data24_43 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 3906 74 (by decide +kernel)) (Block.ok.add holds24_42 (Block.ok.part holds24_43 0 237 (by decide +kernel))))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_40 3552 428) (Block.part data24_41 0 3906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 3552 428 (by decide +kernel)) (Block.ok.part holds24_41 0 3906 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_39 3178 803) (Block.part data24_40 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 3178 803 (by decide +kernel)) (Block.ok.part holds24_40 0 3552 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_38 2873 1107) (Block.part data24_39 0 3178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 2873 1107 (by decide +kernel)) (Block.ok.part holds24_39 0 3178 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_37 2535 1445) (Block.part data24_38 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 2535 1445 (by decide +kernel)) (Block.ok.part holds24_38 0 2873 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_36 2156 1824) (Block.part data24_37 0 2535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 2156 1824 (by decide +kernel)) (Block.ok.part holds24_37 0 2535 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_35 1730 2250) (Block.part data24_36 0 2156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 1730 2250 (by decide +kernel)) (Block.ok.part holds24_36 0 2156 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_34 1442 2538) (Block.part data24_35 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 1442 2538 (by decide +kernel)) (Block.ok.part holds24_35 0 1730 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_33 1274 2706) (Block.part data24_34 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 1274 2706 (by decide +kernel)) (Block.ok.part holds24_34 0 1442 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_32 936 3044) (Block.part data24_33 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 936 3044 (by decide +kernel)) (Block.ok.part holds24_33 0 1274 (by decide +kernel)))
