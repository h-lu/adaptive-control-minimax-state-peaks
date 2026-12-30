module

public import PeakReview.Proofs.Edge16S072.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,075 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 3780 213) (Block.add data18_15 (Block.part data18_16 0 806)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3780 213 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 806 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 2781 1213) (Block.part data18_14 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2781 1213 (by decide +kernel)) (Block.ok.part holds18_14 0 3780 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 1744 2249) (Block.part data18_13 0 2781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1744 2249 (by decide +kernel)) (Block.ok.part holds18_13 0 2781 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 740 3254) (Block.part data18_12 0 1744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 740 3254 (by decide +kernel)) (Block.ok.part holds18_12 0 1744 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3770 224) (Block.add data18_10 (Block.part data18_11 0 740)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3770 224 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 740 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2810 1183) (Block.part data18_9 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2810 1183 (by decide +kernel)) (Block.ok.part holds18_9 0 3770 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1762 2232) (Block.part data18_8 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1762 2232 (by decide +kernel)) (Block.ok.part holds18_8 0 2810 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 831 3162) (Block.part data18_7 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 831 3162 (by decide +kernel)) (Block.ok.part holds18_7 0 1762 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3786 207) (Block.add data18_5 (Block.part data18_6 0 831)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3786 207 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 831 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2805 1189) (Block.part data18_4 0 3786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2805 1189 (by decide +kernel)) (Block.ok.part holds18_4 0 3786 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1893 2100) (Block.part data18_3 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1893 2100 (by decide +kernel)) (Block.ok.part holds18_3 0 2805 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 941 3053) (Block.part data18_2 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 941 3053 (by decide +kernel)) (Block.ok.part holds18_2 0 1893 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 941 (by decide +kernel)))

theorem holds16_50 : Block.ok 16 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_63 2566 1455) data17_64)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_63 2566 1455 (by decide +kernel)) holds17_64)

theorem holds16_49 : Block.ok 16 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_62 1138 2883) (Block.part data17_63 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 1138 2883 (by decide +kernel)) (Block.ok.part holds17_63 0 2566 (by decide +kernel)))

theorem holds16_48 : Block.ok 16 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_60 3837 184) (Block.add data17_61 (Block.part data17_62 0 1138)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_60 3837 184 (by decide +kernel)) (Block.ok.add holds17_61 (Block.ok.part holds17_62 0 1138 (by decide +kernel))))

theorem holds16_47 : Block.ok 16 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_59 2455 1566) (Block.part data17_60 0 3837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 2455 1566 (by decide +kernel)) (Block.ok.part holds17_60 0 3837 (by decide +kernel)))

theorem holds16_46 : Block.ok 16 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_58 1147 2874) (Block.part data17_59 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_58 1147 2874 (by decide +kernel)) (Block.ok.part holds17_59 0 2455 (by decide +kernel)))

theorem holds16_45 : Block.ok 16 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_56 3905 115) (Block.add data17_57 (Block.part data17_58 0 1147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 3905 115 (by decide +kernel)) (Block.ok.add holds17_57 (Block.ok.part holds17_58 0 1147 (by decide +kernel))))

theorem holds16_44 : Block.ok 16 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_55 2647 1374) (Block.part data17_56 0 3905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 2647 1374 (by decide +kernel)) (Block.ok.part holds17_56 0 3905 (by decide +kernel)))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_54 1360 2661) (Block.part data17_55 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 1360 2661 (by decide +kernel)) (Block.ok.part holds17_55 0 2647 (by decide +kernel)))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_53 300 3721) (Block.part data17_54 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 300 3721 (by decide +kernel)) (Block.ok.part holds17_54 0 1360 (by decide +kernel)))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_51 2995 1026) (Block.add data17_52 (Block.part data17_53 0 300)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 2995 1026 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 300 (by decide +kernel))))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_50 1906 2115) (Block.part data17_51 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 1906 2115 (by decide +kernel)) (Block.ok.part holds17_51 0 2995 (by decide +kernel)))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_49 843 3178) (Block.part data17_50 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 843 3178 (by decide +kernel)) (Block.ok.part holds17_50 0 1906 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_47 3796 225) (Block.add data17_48 (Block.part data17_49 0 843)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 3796 225 (by decide +kernel)) (Block.ok.add holds17_48 (Block.ok.part holds17_49 0 843 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_46 2512 1509) (Block.part data17_47 0 3796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 2512 1509 (by decide +kernel)) (Block.ok.part holds17_47 0 3796 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_45 1288 2733) (Block.part data17_46 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 1288 2733 (by decide +kernel)) (Block.ok.part holds17_46 0 2512 (by decide +kernel)))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_44 79 3942) (Block.part data17_45 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 79 3942 (by decide +kernel)) (Block.ok.part holds17_45 0 1288 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_42 2910 1111) (Block.add data17_43 (Block.part data17_44 0 79)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 2910 1111 (by decide +kernel)) (Block.ok.add holds17_43 (Block.ok.part holds17_44 0 79 (by decide +kernel))))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_41 1732 2289) (Block.part data17_42 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 1732 2289 (by decide +kernel)) (Block.ok.part holds17_42 0 2910 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_40 596 3424) (Block.part data17_41 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 596 3424 (by decide +kernel)) (Block.ok.part holds17_41 0 1732 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_38 3657 364) (Block.add data17_39 (Block.part data17_40 0 596)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3657 364 (by decide +kernel)) (Block.ok.add holds17_39 (Block.ok.part holds17_40 0 596 (by decide +kernel))))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_37 2717 1304) (Block.part data17_38 0 3657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 2717 1304 (by decide +kernel)) (Block.ok.part holds17_38 0 3657 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_36 1715 2306) (Block.part data17_37 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 1715 2306 (by decide +kernel)) (Block.ok.part holds17_37 0 2717 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_35 639 3382) (Block.part data17_36 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 639 3382 (by decide +kernel)) (Block.ok.part holds17_36 0 1715 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_33 3781 240) (Block.add data17_34 (Block.part data17_35 0 639)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3781 240 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 639 (by decide +kernel))))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_32 2672 1348) (Block.part data17_33 0 3781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2672 1348 (by decide +kernel)) (Block.ok.part holds17_33 0 3781 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_31 1607 2414) (Block.part data17_32 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1607 2414 (by decide +kernel)) (Block.ok.part holds17_32 0 2672 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_30 572 3449) (Block.part data17_31 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 572 3449 (by decide +kernel)) (Block.ok.part holds17_31 0 1607 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_28 3337 684) (Block.add data17_29 (Block.part data17_30 0 572)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3337 684 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 572 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_27 2254 1767) (Block.part data17_28 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2254 1767 (by decide +kernel)) (Block.ok.part holds17_28 0 3337 (by decide +kernel)))
