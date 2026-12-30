module

public import PeakReview.Proofs.Edge16S026S000.Part00005
public import PeakReview.Proofs.Edge16S026S001.Part00007
public import PeakReview.Proofs.Edge16S026S002.Part00008
public import PeakReview.Proofs.Edge16S026S003.Part00008
public import PeakReview.Proofs.Edge16S026S004.Part00008
public import PeakReview.Proofs.Edge16S026S005.Part00007
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S026.Data

/-! Terminal root 16. The kernel checks every transition on 167,165 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds24_58 : Block.ok 16 data24_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_10 2717 1013) Edge16S026S005.data0_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_10 2717 1013 (by decide +kernel)) Edge16S026S005.holds0_11)

theorem holds24_57 : Block.ok 16 data24_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_9 1776 1955) (Block.part Edge16S026S005.data0_10 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_9 1776 1955 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_10 0 2717 (by decide +kernel)))

theorem holds24_56 : Block.ok 16 data24_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_8 664 3066) (Block.part Edge16S026S005.data0_9 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_8 664 3066 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_9 0 1776 (by decide +kernel)))

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_6 3349 381) (Block.add Edge16S026S005.data0_7 (Block.part Edge16S026S005.data0_8 0 664)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_6 3349 381 (by decide +kernel)) (Block.ok.add Edge16S026S005.holds0_7 (Block.ok.part Edge16S026S005.holds0_8 0 664 (by decide +kernel))))

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_5 2436 1294) (Block.part Edge16S026S005.data0_6 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_5 2436 1294 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_6 0 3349 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_4 1489 2242) (Block.part Edge16S026S005.data0_5 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_4 1489 2242 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_5 0 2436 (by decide +kernel)))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_3 474 3256) (Block.part Edge16S026S005.data0_4 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_3 474 3256 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_4 0 1489 (by decide +kernel)))

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_1 3327 403) (Block.add Edge16S026S005.data0_2 (Block.part Edge16S026S005.data0_3 0 474)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_1 3327 403 (by decide +kernel)) (Block.ok.add Edge16S026S005.holds0_2 (Block.ok.part Edge16S026S005.holds0_3 0 474 (by decide +kernel))))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S005.data0_0 2288 1442) (Block.part Edge16S026S005.data0_1 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S005.holds0_0 2288 1442 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_1 0 3327 (by decide +kernel)))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_11 1218 2513) (Block.part Edge16S026S005.data0_0 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_11 1218 2513 (by decide +kernel)) (Block.ok.part Edge16S026S005.holds0_0 0 2288 (by decide +kernel)))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_10 32 3698) (Block.part Edge16S026S004.data0_11 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_10 32 3698 (by decide +kernel)) (Block.ok.part Edge16S026S004.holds0_11 0 1218 (by decide +kernel)))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_8 2607 1124) (Block.add Edge16S026S004.data0_9 (Block.part Edge16S026S004.data0_10 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_8 2607 1124 (by decide +kernel)) (Block.ok.add Edge16S026S004.holds0_9 (Block.ok.part Edge16S026S004.holds0_10 0 32 (by decide +kernel))))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_7 1557 2173) (Block.part Edge16S026S004.data0_8 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_7 1557 2173 (by decide +kernel)) (Block.ok.part Edge16S026S004.holds0_8 0 2607 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_6 571 3159) (Block.part Edge16S026S004.data0_7 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_6 571 3159 (by decide +kernel)) (Block.ok.part Edge16S026S004.holds0_7 0 1557 (by decide +kernel)))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_4 3456 274) (Block.add Edge16S026S004.data0_5 (Block.part Edge16S026S004.data0_6 0 571)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_4 3456 274 (by decide +kernel)) (Block.ok.add Edge16S026S004.holds0_5 (Block.ok.part Edge16S026S004.holds0_6 0 571 (by decide +kernel))))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_3 2721 1009) (Block.part Edge16S026S004.data0_4 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_3 2721 1009 (by decide +kernel)) (Block.ok.part Edge16S026S004.holds0_4 0 3456 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_2 1882 1849) (Block.part Edge16S026S004.data0_3 0 2721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_2 1882 1849 (by decide +kernel)) (Block.ok.part Edge16S026S004.holds0_3 0 2721 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S004.data0_1 849 2881) (Block.part Edge16S026S004.data0_2 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S004.holds0_1 849 2881 (by decide +kernel)) (Block.ok.part Edge16S026S004.holds0_2 0 1882 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_11 3554 177) (Block.add Edge16S026S004.data0_0 (Block.part Edge16S026S004.data0_1 0 849)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_11 3554 177 (by decide +kernel)) (Block.ok.add Edge16S026S004.holds0_0 (Block.ok.part Edge16S026S004.holds0_1 0 849 (by decide +kernel))))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_10 2682 1048) (Block.part Edge16S026S003.data0_11 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_10 2682 1048 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_11 0 3554 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_9 1838 1893) (Block.part Edge16S026S003.data0_10 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_9 1838 1893 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_10 0 2682 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_8 903 2827) (Block.part Edge16S026S003.data0_9 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_8 903 2827 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_9 0 1838 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_7 175 3556) (Block.part Edge16S026S003.data0_8 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_7 175 3556 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_8 0 903 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_5 3137 593) (Block.add Edge16S026S003.data0_6 (Block.part Edge16S026S003.data0_7 0 175)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_5 3137 593 (by decide +kernel)) (Block.ok.add Edge16S026S003.holds0_6 (Block.ok.part Edge16S026S003.holds0_7 0 175 (by decide +kernel))))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_4 2159 1572) (Block.part Edge16S026S003.data0_5 0 3137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_4 2159 1572 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_5 0 3137 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_3 1308 2422) (Block.part Edge16S026S003.data0_4 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_3 1308 2422 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_4 0 2159 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_2 598 3133) (Block.part Edge16S026S003.data0_3 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_2 598 3133 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_3 0 1308 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S003.data0_0 3597 133) (Block.add Edge16S026S003.data0_1 (Block.part Edge16S026S003.data0_2 0 598)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S003.holds0_0 3597 133 (by decide +kernel)) (Block.ok.add Edge16S026S003.holds0_1 (Block.ok.part Edge16S026S003.holds0_2 0 598 (by decide +kernel))))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_11 2606 1125) (Block.part Edge16S026S003.data0_0 0 3597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_11 2606 1125 (by decide +kernel)) (Block.ok.part Edge16S026S003.holds0_0 0 3597 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_10 1544 2186) (Block.part Edge16S026S002.data0_11 0 2606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_10 1544 2186 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_11 0 2606 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_9 505 3225) (Block.part Edge16S026S002.data0_10 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_9 505 3225 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_10 0 1544 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_7 3286 444) (Block.add Edge16S026S002.data0_8 (Block.part Edge16S026S002.data0_9 0 505)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_7 3286 444 (by decide +kernel)) (Block.ok.add Edge16S026S002.holds0_8 (Block.ok.part Edge16S026S002.holds0_9 0 505 (by decide +kernel))))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_6 2200 1530) (Block.part Edge16S026S002.data0_7 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_6 2200 1530 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_7 0 3286 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_5 1063 2668) (Block.part Edge16S026S002.data0_6 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_5 1063 2668 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_6 0 2200 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_4 21 3709) (Block.part Edge16S026S002.data0_5 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_4 21 3709 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_5 0 1063 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_2 2643 1088) (Block.add Edge16S026S002.data0_3 (Block.part Edge16S026S002.data0_4 0 21)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_2 2643 1088 (by decide +kernel)) (Block.ok.add Edge16S026S002.holds0_3 (Block.ok.part Edge16S026S002.holds0_4 0 21 (by decide +kernel))))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_1 1766 1964) (Block.part Edge16S026S002.data0_2 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_1 1766 1964 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_2 0 2643 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S002.data0_0 864 2866) (Block.part Edge16S026S002.data0_1 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S002.holds0_0 864 2866 (by decide +kernel)) (Block.ok.part Edge16S026S002.holds0_1 0 1766 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_10 3648 82) (Block.add Edge16S026S001.data0_11 (Block.part Edge16S026S002.data0_0 0 864)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_10 3648 82 (by decide +kernel)) (Block.ok.add Edge16S026S001.holds0_11 (Block.ok.part Edge16S026S002.holds0_0 0 864 (by decide +kernel))))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_9 2550 1181) (Block.part Edge16S026S001.data0_10 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_9 2550 1181 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_10 0 3648 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_8 1518 2212) (Block.part Edge16S026S001.data0_9 0 2550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_8 1518 2212 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_9 0 2550 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S026S001.data0_7 728 3003) (Block.part Edge16S026S001.data0_8 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S026S001.holds0_7 728 3003 (by decide +kernel)) (Block.ok.part Edge16S026S001.holds0_8 0 1518 (by decide +kernel)))
