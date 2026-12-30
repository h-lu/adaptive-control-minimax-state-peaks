module

public import PeakReview.Proofs.Edge16S104.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,733 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_57 323 3697) (Block.part data18_58 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 323 3697 (by decide +kernel)) (Block.ok.part holds18_58 0 1842 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_55 2826 1194) (Block.add data18_56 (Block.part data18_57 0 323)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 2826 1194 (by decide +kernel)) (Block.ok.add holds18_56 (Block.ok.part holds18_57 0 323 (by decide +kernel))))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_54 1457 2564) (Block.part data18_55 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 1457 2564 (by decide +kernel)) (Block.ok.part holds18_55 0 2826 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_53 295 3725) (Block.part data18_54 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 295 3725 (by decide +kernel)) (Block.ok.part holds18_54 0 1457 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_51 2896 1124) (Block.add data18_52 (Block.part data18_53 0 295)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 2896 1124 (by decide +kernel)) (Block.ok.add holds18_52 (Block.ok.part holds18_53 0 295 (by decide +kernel))))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_50 1296 2724) (Block.part data18_51 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 1296 2724 (by decide +kernel)) (Block.ok.part holds18_51 0 2896 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_48 3853 167) (Block.add data18_49 (Block.part data18_50 0 1296)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 3853 167 (by decide +kernel)) (Block.ok.add holds18_49 (Block.ok.part holds18_50 0 1296 (by decide +kernel))))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_47 2405 1615) (Block.part data18_48 0 3853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 2405 1615 (by decide +kernel)) (Block.ok.part holds18_48 0 3853 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_46 1010 3010) (Block.part data18_47 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 1010 3010 (by decide +kernel)) (Block.ok.part holds18_47 0 2405 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_44 3721 299) (Block.add data18_45 (Block.part data18_46 0 1010)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 3721 299 (by decide +kernel)) (Block.ok.add holds18_45 (Block.ok.part holds18_46 0 1010 (by decide +kernel))))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_43 2263 1758) (Block.part data18_44 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 2263 1758 (by decide +kernel)) (Block.ok.part holds18_44 0 3721 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_42 658 3362) (Block.part data18_43 0 2263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 658 3362 (by decide +kernel)) (Block.ok.part holds18_43 0 2263 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_40 3076 944) (Block.add data18_41 (Block.part data18_42 0 658)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3076 944 (by decide +kernel)) (Block.ok.add holds18_41 (Block.ok.part holds18_42 0 658 (by decide +kernel))))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 1616 2404) (Block.part data18_40 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1616 2404 (by decide +kernel)) (Block.ok.part holds18_40 0 3076 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 393 3627) (Block.part data18_39 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 393 3627 (by decide +kernel)) (Block.ok.part holds18_39 0 1616 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 3061 959) (Block.add data18_37 (Block.part data18_38 0 393)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3061 959 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 393 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 1759 2261) (Block.part data18_36 0 3061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1759 2261 (by decide +kernel)) (Block.ok.part holds18_36 0 3061 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 426 3594) (Block.part data18_35 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 426 3594 (by decide +kernel)) (Block.ok.part holds18_35 0 1759 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_32 2957 1064) (Block.add data18_33 (Block.part data18_34 0 426)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2957 1064 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 426 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 1651 2369) (Block.part data18_32 0 2957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1651 2369 (by decide +kernel)) (Block.ok.part holds18_32 0 2957 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 446 3574) (Block.part data18_31 0 1651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 446 3574 (by decide +kernel)) (Block.ok.part holds18_31 0 1651 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 3207 813) (Block.add data18_29 (Block.part data18_30 0 446)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3207 813 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 446 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 2059 1961) (Block.part data18_28 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2059 1961 (by decide +kernel)) (Block.ok.part holds18_28 0 3207 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 848 3172) (Block.part data18_27 0 2059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 848 3172 (by decide +kernel)) (Block.ok.part holds18_27 0 2059 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 3689 331) (Block.add data18_25 (Block.part data18_26 0 848)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3689 331 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 848 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 2591 1429) (Block.part data18_24 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2591 1429 (by decide +kernel)) (Block.ok.part holds18_24 0 3689 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 1518 2502) (Block.part data18_23 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1518 2502 (by decide +kernel)) (Block.ok.part holds18_23 0 2591 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 525 3496) (Block.part data18_22 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 525 3496 (by decide +kernel)) (Block.ok.part holds18_22 0 1518 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 3387 633) (Block.add data18_20 (Block.part data18_21 0 525)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3387 633 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 525 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 2471 1549) (Block.part data18_19 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2471 1549 (by decide +kernel)) (Block.ok.part holds18_19 0 3387 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 1446 2574) (Block.part data18_18 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1446 2574 (by decide +kernel)) (Block.ok.part holds18_18 0 2471 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 357 3663) (Block.part data18_17 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 357 3663 (by decide +kernel)) (Block.ok.part holds18_17 0 1446 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 3349 671) (Block.add data18_15 (Block.part data18_16 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3349 671 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 357 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 2310 1710) (Block.part data18_14 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2310 1710 (by decide +kernel)) (Block.ok.part holds18_14 0 3349 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1560 2460) (Block.part data18_13 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1560 2460 (by decide +kernel)) (Block.ok.part holds18_13 0 2310 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 617 3403) (Block.part data18_12 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 617 3403 (by decide +kernel)) (Block.ok.part holds18_12 0 1560 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3314 706) (Block.add data18_10 (Block.part data18_11 0 617)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3314 706 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 617 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2582 1438) (Block.part data18_9 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2582 1438 (by decide +kernel)) (Block.ok.part holds18_9 0 3314 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1620 2400) (Block.part data18_8 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1620 2400 (by decide +kernel)) (Block.ok.part holds18_8 0 2582 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 717 3303) (Block.part data18_7 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 717 3303 (by decide +kernel)) (Block.ok.part holds18_7 0 1620 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 57 3963) (Block.part data18_6 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 57 3963 (by decide +kernel)) (Block.ok.part holds18_6 0 717 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2964 1056) (Block.add data18_4 (Block.part data18_5 0 57)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2964 1056 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 57 (by decide +kernel))))
