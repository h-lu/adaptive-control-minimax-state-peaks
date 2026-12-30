module

public import PeakReview.Proofs.Edge16S031.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,957 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_19 1029 2923) (Block.part data24_20 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 1029 2923 (by decide +kernel)) (Block.ok.part holds24_20 0 1763 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_18 289 3663) (Block.part data24_19 0 1029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 289 3663 (by decide +kernel)) (Block.ok.part holds24_19 0 1029 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_16 3783 169) (Block.add data24_17 (Block.part data24_18 0 289)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3783 169 (by decide +kernel)) (Block.ok.add holds24_17 (Block.ok.part holds24_18 0 289 (by decide +kernel))))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_15 3085 868) (Block.part data24_16 0 3783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3085 868 (by decide +kernel)) (Block.ok.part holds24_16 0 3783 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_14 2299 1653) (Block.part data24_15 0 3085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 2299 1653 (by decide +kernel)) (Block.ok.part holds24_15 0 3085 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_13 1483 2469) (Block.part data24_14 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1483 2469 (by decide +kernel)) (Block.ok.part holds24_14 0 2299 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_12 747 3206) (Block.part data24_13 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 747 3206 (by decide +kernel)) (Block.ok.part holds24_13 0 1483 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 3874 79) (Block.add data24_11 (Block.part data24_12 0 747)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3874 79 (by decide +kernel)) (Block.ok.add holds24_11 (Block.ok.part holds24_12 0 747 (by decide +kernel))))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 3157 795) (Block.part data24_10 0 3874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3157 795 (by decide +kernel)) (Block.ok.part holds24_10 0 3874 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 2293 1659) (Block.part data24_9 0 3157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2293 1659 (by decide +kernel)) (Block.ok.part holds24_9 0 3157 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 1507 2446) (Block.part data24_8 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1507 2446 (by decide +kernel)) (Block.ok.part holds24_8 0 2293 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 765 3187) (Block.part data24_7 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 765 3187 (by decide +kernel)) (Block.ok.part holds24_7 0 1507 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 104 3849) (Block.part data24_6 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 104 3849 (by decide +kernel)) (Block.ok.part holds24_6 0 765 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 3770 182) (Block.add data24_4 (Block.part data24_5 0 104)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3770 182 (by decide +kernel)) (Block.ok.add holds24_4 (Block.ok.part holds24_5 0 104 (by decide +kernel))))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3345 608) (Block.part data24_3 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3345 608 (by decide +kernel)) (Block.ok.part holds24_3 0 3770 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3111 841) (Block.part data24_2 0 3345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3111 841 (by decide +kernel)) (Block.ok.part holds24_2 0 3345 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3259 693) (Block.part data24_1 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3259 693 (by decide +kernel)) (Block.ok.part holds24_1 0 3111 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3259 (by decide +kernel))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.part data23_41 818 3177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_41 818 3177 (by decide +kernel))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_40 1393 2601) (Block.part data23_41 0 818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 1393 2601 (by decide +kernel)) (Block.ok.part holds23_41 0 818 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_39 1807 2188) (Block.part data23_40 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 1807 2188 (by decide +kernel)) (Block.ok.part holds23_40 0 1393 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_38 2234 1760) (Block.part data23_39 0 1807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 2234 1760 (by decide +kernel)) (Block.ok.part holds23_39 0 1807 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_37 2646 1349) (Block.part data23_38 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 2646 1349 (by decide +kernel)) (Block.ok.part holds23_38 0 2234 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_36 2764 1230) (Block.part data23_37 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 2764 1230 (by decide +kernel)) (Block.ok.part holds23_37 0 2646 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_35 2897 1097) (Block.part data23_36 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 2897 1097 (by decide +kernel)) (Block.ok.part holds23_36 0 2764 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_34 3060 935) (Block.part data23_35 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3060 935 (by decide +kernel)) (Block.ok.part holds23_35 0 2897 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_33 3144 850) (Block.part data23_34 0 3060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 3144 850 (by decide +kernel)) (Block.ok.part holds23_34 0 3060 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_32 3237 758) (Block.part data23_33 0 3144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 3237 758 (by decide +kernel)) (Block.ok.part holds23_33 0 3144 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_31 3549 445) (Block.part data23_32 0 3237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3549 445 (by decide +kernel)) (Block.ok.part holds23_32 0 3237 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_30 3783 211) (Block.part data23_31 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 3783 211 (by decide +kernel)) (Block.ok.part holds23_31 0 3549 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_29 3877 118) (Block.part data23_30 0 3783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 3877 118 (by decide +kernel)) (Block.ok.part holds23_30 0 3783 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_28 3922 72) (Block.part data23_29 0 3877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 3922 72 (by decide +kernel)) (Block.ok.part holds23_29 0 3877 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.part data23_28 67 3855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_28 67 3855 (by decide +kernel))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_27 106 3889) (Block.part data23_28 0 67))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 106 3889 (by decide +kernel)) (Block.ok.part holds23_28 0 67 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_26 77 3917) (Block.part data23_27 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 77 3917 (by decide +kernel)) (Block.ok.part holds23_27 0 106 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_25 96 3898) (Block.part data23_26 0 77))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 96 3898 (by decide +kernel)) (Block.ok.part holds23_26 0 77 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_24 116 3879) (Block.part data23_25 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 116 3879 (by decide +kernel)) (Block.ok.part holds23_25 0 96 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 161 3833) (Block.part data23_24 0 116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 161 3833 (by decide +kernel)) (Block.ok.part holds23_24 0 116 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 181 3814) (Block.part data23_23 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 181 3814 (by decide +kernel)) (Block.ok.part holds23_23 0 161 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 240 3754) (Block.part data23_22 0 181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 240 3754 (by decide +kernel)) (Block.ok.part holds23_22 0 181 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 446 3548) (Block.part data23_21 0 240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 446 3548 (by decide +kernel)) (Block.ok.part holds23_21 0 240 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 562 3433) (Block.part data23_20 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 562 3433 (by decide +kernel)) (Block.ok.part holds23_20 0 446 (by decide +kernel)))
