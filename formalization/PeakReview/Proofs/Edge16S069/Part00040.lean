module

public import PeakReview.Proofs.Edge16S069.Part00034

/-! Terminal root 16. The kernel checks every transition on 145,002 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_43 2901 1073) (Block.part data20_44 0 3009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2901 1073 (by decide +kernel)) (Block.ok.part holds20_44 0 3009 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_42 2830 1143) (Block.part data20_43 0 2901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2830 1143 (by decide +kernel)) (Block.ok.part holds20_43 0 2901 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_41 2624 1350) (Block.part data20_42 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 2624 1350 (by decide +kernel)) (Block.ok.part holds20_42 0 2830 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_40 2439 1534) (Block.part data20_41 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2439 1534 (by decide +kernel)) (Block.ok.part holds20_41 0 2624 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_39 2221 1753) (Block.part data20_40 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2221 1753 (by decide +kernel)) (Block.ok.part holds20_40 0 2439 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_38 2007 1966) (Block.part data20_39 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2007 1966 (by decide +kernel)) (Block.ok.part holds20_39 0 2221 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_37 1758 2216) (Block.part data20_38 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 1758 2216 (by decide +kernel)) (Block.ok.part holds20_38 0 2007 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_36 1505 2469) (Block.part data20_37 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 1505 2469 (by decide +kernel)) (Block.ok.part holds20_37 0 1758 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_35 1339 2634) (Block.part data20_36 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 1339 2634 (by decide +kernel)) (Block.ok.part holds20_36 0 1505 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_34 1237 2737) (Block.part data20_35 0 1339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 1237 2737 (by decide +kernel)) (Block.ok.part holds20_35 0 1339 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 1050 2923) (Block.part data20_34 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 1050 2923 (by decide +kernel)) (Block.ok.part holds20_34 0 1237 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 898 3076) (Block.part data20_33 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 898 3076 (by decide +kernel)) (Block.ok.part holds20_33 0 1050 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 738 3236) (Block.part data20_32 0 898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 738 3236 (by decide +kernel)) (Block.ok.part holds20_32 0 898 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 750 3223) (Block.part data20_31 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 750 3223 (by decide +kernel)) (Block.ok.part holds20_31 0 738 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 730 3244) (Block.part data20_30 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 730 3244 (by decide +kernel)) (Block.ok.part holds20_30 0 750 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 797 3176) (Block.part data20_29 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 797 3176 (by decide +kernel)) (Block.ok.part holds20_29 0 730 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 783 3191) (Block.part data20_28 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 783 3191 (by decide +kernel)) (Block.ok.part holds20_28 0 797 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 704 3269) (Block.part data20_27 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 704 3269 (by decide +kernel)) (Block.ok.part holds20_27 0 783 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 539 3435) (Block.part data20_26 0 704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 539 3435 (by decide +kernel)) (Block.ok.part holds20_26 0 704 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 403 3571) (Block.part data20_25 0 539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 403 3571 (by decide +kernel)) (Block.ok.part holds20_25 0 539 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 305 3668) (Block.part data20_24 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 305 3668 (by decide +kernel)) (Block.ok.part holds20_24 0 403 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 439 3535) (Block.part data20_23 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 439 3535 (by decide +kernel)) (Block.ok.part holds20_23 0 305 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 643 3330) (Block.part data20_22 0 439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 643 3330 (by decide +kernel)) (Block.ok.part holds20_22 0 439 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 757 3217) (Block.part data20_21 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 757 3217 (by decide +kernel)) (Block.ok.part holds20_21 0 643 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 968 3005) (Block.part data20_20 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 968 3005 (by decide +kernel)) (Block.ok.part holds20_20 0 757 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 1306 2668) (Block.part data20_19 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1306 2668 (by decide +kernel)) (Block.ok.part holds20_19 0 968 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 1618 2356) (Block.part data20_18 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1618 2356 (by decide +kernel)) (Block.ok.part holds20_18 0 1306 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 1798 2175) (Block.part data20_17 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1798 2175 (by decide +kernel)) (Block.ok.part holds20_17 0 1618 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 2185 1789) (Block.part data20_16 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2185 1789 (by decide +kernel)) (Block.ok.part holds20_16 0 1798 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 2470 1503) (Block.part data20_15 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2470 1503 (by decide +kernel)) (Block.ok.part holds20_15 0 2185 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 2603 1371) (Block.part data20_14 0 2470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2603 1371 (by decide +kernel)) (Block.ok.part holds20_14 0 2470 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2824 1150) (Block.part data20_13 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2824 1150 (by decide +kernel)) (Block.ok.part holds20_13 0 2603 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 3122 851) (Block.part data20_12 0 2824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3122 851 (by decide +kernel)) (Block.ok.part holds20_12 0 2824 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3410 564) (Block.part data20_11 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3410 564 (by decide +kernel)) (Block.ok.part holds20_11 0 3122 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3530 443) (Block.part data20_10 0 3410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3530 443 (by decide +kernel)) (Block.ok.part holds20_10 0 3410 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3826 148) (Block.part data20_9 0 3530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3826 148 (by decide +kernel)) (Block.ok.part holds20_9 0 3530 (by decide +kernel)))
