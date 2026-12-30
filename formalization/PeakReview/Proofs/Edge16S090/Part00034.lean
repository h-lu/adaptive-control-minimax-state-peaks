module

public import PeakReview.Proofs.Edge16S090.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,092 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_15 1075 2911) (Block.part data24_16 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1075 2911 (by decide +kernel)) (Block.ok.part holds24_16 0 1351 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_14 622 3363) (Block.part data24_15 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 622 3363 (by decide +kernel)) (Block.ok.part holds24_15 0 1075 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_13 236 3750) (Block.part data24_14 0 622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 236 3750 (by decide +kernel)) (Block.ok.part holds24_14 0 622 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 3810 176) (Block.add data24_12 (Block.part data24_13 0 236)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3810 176 (by decide +kernel)) (Block.ok.add holds24_12 (Block.ok.part holds24_13 0 236 (by decide +kernel))))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 3253 733) (Block.part data24_11 0 3810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3253 733 (by decide +kernel)) (Block.ok.part holds24_11 0 3810 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 2843 1142) (Block.part data24_10 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2843 1142 (by decide +kernel)) (Block.ok.part holds24_10 0 3253 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 2485 1501) (Block.part data24_9 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2485 1501 (by decide +kernel)) (Block.ok.part holds24_9 0 2843 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 2309 1676) (Block.part data24_8 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2309 1676 (by decide +kernel)) (Block.ok.part holds24_8 0 2485 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 1865 2121) (Block.part data24_7 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1865 2121 (by decide +kernel)) (Block.ok.part holds24_7 0 2309 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 1457 2529) (Block.part data24_6 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1457 2529 (by decide +kernel)) (Block.ok.part holds24_6 0 1865 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 997 2988) (Block.part data24_5 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 997 2988 (by decide +kernel)) (Block.ok.part holds24_5 0 1457 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 583 3403) (Block.part data24_4 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 583 3403 (by decide +kernel)) (Block.ok.part holds24_4 0 997 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 252 3733) (Block.part data24_3 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 252 3733 (by decide +kernel)) (Block.ok.part holds24_3 0 583 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 72 3914) (Block.part data24_2 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 72 3914 (by decide +kernel)) (Block.ok.part holds24_2 0 252 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 72))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 72 (by decide +kernel)))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.part data23_55 76 3952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_55 76 3952 (by decide +kernel))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part data23_53 3989 38) (Block.add data23_54 (Block.part data23_55 0 76)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_53 3989 38 (by decide +kernel)) (Block.ok.add holds23_54 (Block.ok.part holds23_55 0 76 (by decide +kernel))))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part data23_52 3888 139) (Block.part data23_53 0 3989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 3888 139 (by decide +kernel)) (Block.ok.part holds23_53 0 3989 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_51 3866 161) (Block.part data23_52 0 3888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 3866 161 (by decide +kernel)) (Block.ok.part holds23_52 0 3888 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_50 3924 104) (Block.part data23_51 0 3866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 3924 104 (by decide +kernel)) (Block.ok.part holds23_51 0 3866 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_49 3898 129) (Block.part data23_50 0 3924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 3898 129 (by decide +kernel)) (Block.ok.part holds23_50 0 3924 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_48 3813 214) (Block.part data23_49 0 3898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 3813 214 (by decide +kernel)) (Block.ok.part holds23_49 0 3898 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_47 3702 325) (Block.part data23_48 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 3702 325 (by decide +kernel)) (Block.ok.part holds23_48 0 3813 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_46 3668 359) (Block.part data23_47 0 3702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 3668 359 (by decide +kernel)) (Block.ok.part holds23_47 0 3702 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_45 3625 402) (Block.part data23_46 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 3625 402 (by decide +kernel)) (Block.ok.part holds23_46 0 3668 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_44 3611 417) (Block.part data23_45 0 3625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 3611 417 (by decide +kernel)) (Block.ok.part holds23_45 0 3625 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_43 3649 378) (Block.part data23_44 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 3649 378 (by decide +kernel)) (Block.ok.part holds23_44 0 3611 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_42 3685 342) (Block.part data23_43 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 3685 342 (by decide +kernel)) (Block.ok.part holds23_43 0 3649 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_41 3658 369) (Block.part data23_42 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 3658 369 (by decide +kernel)) (Block.ok.part holds23_42 0 3685 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_40 3523 504) (Block.part data23_41 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 3523 504 (by decide +kernel)) (Block.ok.part holds23_41 0 3658 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_39 3509 519) (Block.part data23_40 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 3509 519 (by decide +kernel)) (Block.ok.part holds23_40 0 3523 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_38 3331 696) (Block.part data23_39 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 3331 696 (by decide +kernel)) (Block.ok.part holds23_39 0 3509 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_37 3098 929) (Block.part data23_38 0 3331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 3098 929 (by decide +kernel)) (Block.ok.part holds23_38 0 3331 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_36 2953 1074) (Block.part data23_37 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 2953 1074 (by decide +kernel)) (Block.ok.part holds23_37 0 3098 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_35 2837 1190) (Block.part data23_36 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 2837 1190 (by decide +kernel)) (Block.ok.part holds23_36 0 2953 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_34 2653 1374) (Block.part data23_35 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 2653 1374 (by decide +kernel)) (Block.ok.part holds23_35 0 2837 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_33 2419 1609) (Block.part data23_34 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 2419 1609 (by decide +kernel)) (Block.ok.part holds23_34 0 2653 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_32 2206 1821) (Block.part data23_33 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2206 1821 (by decide +kernel)) (Block.ok.part holds23_33 0 2419 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_31 2055 1972) (Block.part data23_32 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2055 1972 (by decide +kernel)) (Block.ok.part holds23_32 0 2206 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_30 1981 2046) (Block.part data23_31 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 1981 2046 (by decide +kernel)) (Block.ok.part holds23_31 0 2055 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_29 1853 2174) (Block.part data23_30 0 1981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 1853 2174 (by decide +kernel)) (Block.ok.part holds23_30 0 1981 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_28 1872 2155) (Block.part data23_29 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 1872 2155 (by decide +kernel)) (Block.ok.part holds23_29 0 1853 (by decide +kernel)))
