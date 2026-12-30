module

public import PeakReview.Proofs.Edge16S099.Part00055

/-! Terminal root 16. The kernel checks every transition on 164,834 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2793 1224) (Block.part data21_5 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2793 1224 (by decide +kernel)) (Block.ok.part holds21_5 0 2170 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3639 378) (Block.part data21_4 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3639 378 (by decide +kernel)) (Block.ok.part holds21_4 0 2793 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 279 3360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 279 3360 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1117 2901) (Block.part data21_3 0 279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1117 2901 (by decide +kernel)) (Block.ok.part holds21_3 0 279 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2005 2012) (Block.part data21_2 0 1117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2005 2012 (by decide +kernel)) (Block.ok.part holds21_2 0 1117 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3090 927) (Block.part data21_1 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3090 927 (by decide +kernel)) (Block.ok.part holds21_1 0 2005 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3090)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3090 (by decide +kernel))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.part data20_28 646 3341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_28 646 3341 (by decide +kernel))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_27 1219 2767) (Block.part data20_28 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1219 2767 (by decide +kernel)) (Block.ok.part holds20_28 0 646 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_26 1635 2351) (Block.part data20_27 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1635 2351 (by decide +kernel)) (Block.ok.part holds20_27 0 1219 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_25 1904 2082) (Block.part data20_26 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1904 2082 (by decide +kernel)) (Block.ok.part holds20_26 0 1635 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_24 2167 1819) (Block.part data20_25 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2167 1819 (by decide +kernel)) (Block.ok.part holds20_25 0 1904 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_23 2475 1511) (Block.part data20_24 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2475 1511 (by decide +kernel)) (Block.ok.part holds20_24 0 2167 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_22 2620 1366) (Block.part data20_23 0 2475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2620 1366 (by decide +kernel)) (Block.ok.part holds20_23 0 2475 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_21 2744 1242) (Block.part data20_22 0 2620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2744 1242 (by decide +kernel)) (Block.ok.part holds20_22 0 2620 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_20 2871 1115) (Block.part data20_21 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2871 1115 (by decide +kernel)) (Block.ok.part holds20_21 0 2744 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_19 2922 1065) (Block.part data20_20 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2922 1065 (by decide +kernel)) (Block.ok.part holds20_20 0 2871 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_18 2849 1137) (Block.part data20_19 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2849 1137 (by decide +kernel)) (Block.ok.part holds20_19 0 2922 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_17 2763 1223) (Block.part data20_18 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2763 1223 (by decide +kernel)) (Block.ok.part holds20_18 0 2849 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_16 2690 1296) (Block.part data20_17 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2690 1296 (by decide +kernel)) (Block.ok.part holds20_17 0 2763 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_15 2589 1397) (Block.part data20_16 0 2690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2589 1397 (by decide +kernel)) (Block.ok.part holds20_16 0 2690 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 2563 1423) (Block.part data20_15 0 2589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2563 1423 (by decide +kernel)) (Block.ok.part holds20_15 0 2589 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_13 2552 1434) (Block.part data20_14 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2552 1434 (by decide +kernel)) (Block.ok.part holds20_14 0 2563 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_12 2648 1338) (Block.part data20_13 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2648 1338 (by decide +kernel)) (Block.ok.part holds20_13 0 2552 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_11 2946 1040) (Block.part data20_12 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2946 1040 (by decide +kernel)) (Block.ok.part holds20_12 0 2648 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 3344 642) (Block.part data20_11 0 2946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3344 642 (by decide +kernel)) (Block.ok.part holds20_11 0 2946 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 3838 149) (Block.part data20_10 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3838 149 (by decide +kernel)) (Block.ok.part holds20_10 0 3344 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.part data20_9 572 3266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 572 3266 (by decide +kernel))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 1214 2772) (Block.part data20_9 0 572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1214 2772 (by decide +kernel)) (Block.ok.part holds20_9 0 572 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 1771 2215) (Block.part data20_8 0 1214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1771 2215 (by decide +kernel)) (Block.ok.part holds20_8 0 1214 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 2253 1733) (Block.part data20_7 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2253 1733 (by decide +kernel)) (Block.ok.part holds20_7 0 1771 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2839 1147) (Block.part data20_6 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2839 1147 (by decide +kernel)) (Block.ok.part holds20_6 0 2253 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3519 467) (Block.part data20_5 0 2839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3519 467 (by decide +kernel)) (Block.ok.part holds20_5 0 2839 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_4 56 3463)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 56 3463 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 706 3280) (Block.part data20_4 0 56))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 706 3280 (by decide +kernel)) (Block.ok.part holds20_4 0 56 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1474 2512) (Block.part data20_3 0 706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1474 2512 (by decide +kernel)) (Block.ok.part holds20_3 0 706 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2438 1548) (Block.part data20_2 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2438 1548 (by decide +kernel)) (Block.ok.part holds20_2 0 1474 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3271 715) (Block.part data20_1 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3271 715 (by decide +kernel)) (Block.ok.part holds20_1 0 2438 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3271)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3271 (by decide +kernel))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_30 3346 561) data19_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3346 561 (by decide +kernel)) holds19_31)

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_29 2673 1234) (Block.part data19_30 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2673 1234 (by decide +kernel)) (Block.ok.part holds19_30 0 3346 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_28 2038 1869) (Block.part data19_29 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2038 1869 (by decide +kernel)) (Block.ok.part holds19_29 0 2673 (by decide +kernel)))
