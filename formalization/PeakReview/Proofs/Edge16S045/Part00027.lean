module

public import PeakReview.Proofs.Edge16S045.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,046 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S045
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_4 1042 2821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1042 2821 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2233 1784) (Block.part data21_4 0 1042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2233 1784 (by decide +kernel)) (Block.ok.part holds21_4 0 1042 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3412 604) (Block.part data21_3 0 2233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3412 604 (by decide +kernel)) (Block.ok.part holds21_3 0 2233 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 557 2855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 557 2855 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1635 2382) (Block.part data21_2 0 557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1635 2382 (by decide +kernel)) (Block.ok.part holds21_2 0 557 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2891 1125) (Block.part data21_1 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2891 1125 (by decide +kernel)) (Block.ok.part holds21_1 0 1635 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2891)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2891 (by decide +kernel))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.part data20_30 752 3196)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_30 752 3196 (by decide +kernel))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_29 1335 2612) (Block.part data20_30 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 1335 2612 (by decide +kernel)) (Block.ok.part holds20_30 0 752 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_28 1903 2044) (Block.part data20_29 0 1335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1903 2044 (by decide +kernel)) (Block.ok.part holds20_29 0 1335 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_27 2561 1386) (Block.part data20_28 0 1903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2561 1386 (by decide +kernel)) (Block.ok.part holds20_28 0 1903 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_26 3123 824) (Block.part data20_27 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3123 824 (by decide +kernel)) (Block.ok.part holds20_27 0 2561 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_25 3690 258) (Block.part data20_26 0 3123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3690 258 (by decide +kernel)) (Block.ok.part holds20_26 0 3123 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.part data20_25 304 3386)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_25 304 3386 (by decide +kernel))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 657 3290) (Block.part data20_25 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 657 3290 (by decide +kernel)) (Block.ok.part holds20_25 0 304 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 1091 2856) (Block.part data20_24 0 657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 1091 2856 (by decide +kernel)) (Block.ok.part holds20_24 0 657 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 1498 2449) (Block.part data20_23 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1498 2449 (by decide +kernel)) (Block.ok.part holds20_23 0 1091 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 1763 2184) (Block.part data20_22 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1763 2184 (by decide +kernel)) (Block.ok.part holds20_22 0 1498 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 2001 1947) (Block.part data20_21 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2001 1947 (by decide +kernel)) (Block.ok.part holds20_21 0 1763 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 2253 1694) (Block.part data20_20 0 2001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2253 1694 (by decide +kernel)) (Block.ok.part holds20_20 0 2001 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 2391 1556) (Block.part data20_19 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2391 1556 (by decide +kernel)) (Block.ok.part holds20_19 0 2253 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 2664 1283) (Block.part data20_18 0 2391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2664 1283 (by decide +kernel)) (Block.ok.part holds20_18 0 2391 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 2972 975) (Block.part data20_17 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2972 975 (by decide +kernel)) (Block.ok.part holds20_17 0 2664 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 3304 644) (Block.part data20_16 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3304 644 (by decide +kernel)) (Block.ok.part holds20_16 0 2972 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 3467 480) (Block.part data20_15 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3467 480 (by decide +kernel)) (Block.ok.part holds20_15 0 3304 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 3613 334) (Block.part data20_14 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3613 334 (by decide +kernel)) (Block.ok.part holds20_14 0 3467 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 3824 123) (Block.part data20_13 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3824 123 (by decide +kernel)) (Block.ok.part holds20_13 0 3613 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.part data20_12 27 3797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 27 3797 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 263 3684) (Block.part data20_12 0 27))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 263 3684 (by decide +kernel)) (Block.ok.part holds20_12 0 27 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 564 3384) (Block.part data20_11 0 263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 564 3384 (by decide +kernel)) (Block.ok.part holds20_11 0 263 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 921 3026) (Block.part data20_10 0 564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 921 3026 (by decide +kernel)) (Block.ok.part holds20_10 0 564 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 1177 2770) (Block.part data20_9 0 921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1177 2770 (by decide +kernel)) (Block.ok.part holds20_9 0 921 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1510 2437) (Block.part data20_8 0 1177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1510 2437 (by decide +kernel)) (Block.ok.part holds20_8 0 1177 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1765 2182) (Block.part data20_7 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1765 2182 (by decide +kernel)) (Block.ok.part holds20_7 0 1510 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 2020 1928) (Block.part data20_6 0 1765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2020 1928 (by decide +kernel)) (Block.ok.part holds20_6 0 1765 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2333 1614) (Block.part data20_5 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2333 1614 (by decide +kernel)) (Block.ok.part holds20_5 0 2020 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2657 1290) (Block.part data20_4 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2657 1290 (by decide +kernel)) (Block.ok.part holds20_4 0 2333 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2955 992) (Block.part data20_3 0 2657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2955 992 (by decide +kernel)) (Block.ok.part holds20_3 0 2657 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3198 749) (Block.part data20_2 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3198 749 (by decide +kernel)) (Block.ok.part holds20_2 0 2955 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3582 365) (Block.part data20_1 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3582 365 (by decide +kernel)) (Block.ok.part holds20_1 0 3198 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3582 (by decide +kernel))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_32 3944 10) data19_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3944 10 (by decide +kernel)) holds19_33)
