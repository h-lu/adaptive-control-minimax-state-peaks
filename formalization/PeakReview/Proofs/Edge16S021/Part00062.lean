module

public import PeakReview.Proofs.Edge16S021.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,837 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_13 340 3621) (Block.part data20_14 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 340 3621 (by decide +kernel)) (Block.ok.part holds20_14 0 825 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 3937 24) (Block.add data20_12 (Block.part data20_13 0 340)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3937 24 (by decide +kernel)) (Block.ok.add holds20_12 (Block.ok.part holds20_13 0 340 (by decide +kernel))))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 3471 490) (Block.part data20_11 0 3937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3471 490 (by decide +kernel)) (Block.ok.part holds20_11 0 3937 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 3067 894) (Block.part data20_10 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3067 894 (by decide +kernel)) (Block.ok.part holds20_10 0 3471 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 2657 1304) (Block.part data20_9 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2657 1304 (by decide +kernel)) (Block.ok.part holds20_9 0 3067 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 2270 1692) (Block.part data20_8 0 2657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2270 1692 (by decide +kernel)) (Block.ok.part holds20_8 0 2657 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 2043 1918) (Block.part data20_7 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2043 1918 (by decide +kernel)) (Block.ok.part holds20_7 0 2270 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1776 2185) (Block.part data20_6 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1776 2185 (by decide +kernel)) (Block.ok.part holds20_6 0 2043 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1434 2527) (Block.part data20_5 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1434 2527 (by decide +kernel)) (Block.ok.part holds20_5 0 1776 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 941 3020) (Block.part data20_4 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 941 3020 (by decide +kernel)) (Block.ok.part holds20_4 0 1434 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 569 3392) (Block.part data20_3 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 569 3392 (by decide +kernel)) (Block.ok.part holds20_3 0 941 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 173 3788) (Block.part data20_2 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 173 3788 (by decide +kernel)) (Block.ok.part holds20_2 0 569 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 173 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_45 3437 573) data19_46)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3437 573 (by decide +kernel)) holds19_46)

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_44 2674 1335) (Block.part data19_45 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 2674 1335 (by decide +kernel)) (Block.ok.part holds19_45 0 3437 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 2117 1893) (Block.part data19_44 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2117 1893 (by decide +kernel)) (Block.ok.part holds19_44 0 2674 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 1638 2372) (Block.part data19_43 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1638 2372 (by decide +kernel)) (Block.ok.part holds19_43 0 2117 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 988 3021) (Block.part data19_42 0 1638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 988 3021 (by decide +kernel)) (Block.ok.part holds19_42 0 1638 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 554 3456) (Block.part data19_41 0 988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 554 3456 (by decide +kernel)) (Block.ok.part holds19_41 0 988 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_38 3942 67) (Block.add data19_39 (Block.part data19_40 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3942 67 (by decide +kernel)) (Block.ok.add holds19_39 (Block.ok.part holds19_40 0 554 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 3189 821) (Block.part data19_38 0 3942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3189 821 (by decide +kernel)) (Block.ok.part holds19_38 0 3942 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 2417 1593) (Block.part data19_37 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2417 1593 (by decide +kernel)) (Block.ok.part holds19_37 0 3189 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 1966 2043) (Block.part data19_36 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 1966 2043 (by decide +kernel)) (Block.ok.part holds19_36 0 2417 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 1560 2450) (Block.part data19_35 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1560 2450 (by decide +kernel)) (Block.ok.part holds19_35 0 1966 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 1035 2974) (Block.part data19_34 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1035 2974 (by decide +kernel)) (Block.ok.part holds19_34 0 1560 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 339 3671) (Block.part data19_33 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 339 3671 (by decide +kernel)) (Block.ok.part holds19_33 0 1035 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 3653 356) (Block.add data19_31 (Block.part data19_32 0 339)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3653 356 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 339 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 2877 1133) (Block.part data19_30 0 3653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2877 1133 (by decide +kernel)) (Block.ok.part holds19_30 0 3653 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 2218 1792) (Block.part data19_29 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2218 1792 (by decide +kernel)) (Block.ok.part holds19_29 0 2877 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 1565 2444) (Block.part data19_28 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1565 2444 (by decide +kernel)) (Block.ok.part holds19_28 0 2218 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 998 3012) (Block.part data19_27 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 998 3012 (by decide +kernel)) (Block.ok.part holds19_27 0 1565 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 532 3478) (Block.part data19_26 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 532 3478 (by decide +kernel)) (Block.ok.part holds19_26 0 998 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 4009 1) (Block.add data19_24 (Block.part data19_25 0 532)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 4009 1 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 532 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 3421 588) (Block.part data19_23 0 4009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3421 588 (by decide +kernel)) (Block.ok.part holds19_23 0 4009 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 2751 1259) (Block.part data19_22 0 3421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2751 1259 (by decide +kernel)) (Block.ok.part holds19_22 0 3421 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 2111 1899) (Block.part data19_21 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2111 1899 (by decide +kernel)) (Block.ok.part holds19_21 0 2751 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 1427 2582) (Block.part data19_20 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1427 2582 (by decide +kernel)) (Block.ok.part holds19_20 0 2111 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 565 3445) (Block.part data19_19 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 565 3445 (by decide +kernel)) (Block.ok.part holds19_19 0 1427 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 3800 209) (Block.add data19_17 (Block.part data19_18 0 565)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3800 209 (by decide +kernel)) (Block.ok.add holds19_17 (Block.ok.part holds19_18 0 565 (by decide +kernel))))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 3030 980) (Block.part data19_16 0 3800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3030 980 (by decide +kernel)) (Block.ok.part holds19_16 0 3800 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 2460 1550) (Block.part data19_15 0 3030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2460 1550 (by decide +kernel)) (Block.ok.part holds19_15 0 3030 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 1760 2249) (Block.part data19_14 0 2460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1760 2249 (by decide +kernel)) (Block.ok.part holds19_14 0 2460 (by decide +kernel)))
