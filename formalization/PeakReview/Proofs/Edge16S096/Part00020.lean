module

public import PeakReview.Proofs.Edge16S096.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,300 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_28 2820 1196) (Block.part data23_29 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2820 1196 (by decide +kernel)) (Block.ok.part holds23_29 0 3115 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_27 2400 1615) (Block.part data23_28 0 2820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2400 1615 (by decide +kernel)) (Block.ok.part holds23_28 0 2820 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_26 2183 1833) (Block.part data23_27 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2183 1833 (by decide +kernel)) (Block.ok.part holds23_27 0 2400 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_25 1792 2224) (Block.part data23_26 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 1792 2224 (by decide +kernel)) (Block.ok.part holds23_26 0 2183 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_24 1357 2658) (Block.part data23_25 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1357 2658 (by decide +kernel)) (Block.ok.part holds23_25 0 1792 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_23 759 3257) (Block.part data23_24 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 759 3257 (by decide +kernel)) (Block.ok.part holds23_24 0 1357 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_22 179 3837) (Block.part data23_23 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 179 3837 (by decide +kernel)) (Block.ok.part holds23_23 0 759 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_20 3821 195) (Block.add data23_21 (Block.part data23_22 0 179)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 3821 195 (by decide +kernel)) (Block.ok.add holds23_21 (Block.ok.part holds23_22 0 179 (by decide +kernel))))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_19 3721 295) (Block.part data23_20 0 3821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 3721 295 (by decide +kernel)) (Block.ok.part holds23_20 0 3821 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_18 3449 566) (Block.part data23_19 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3449 566 (by decide +kernel)) (Block.ok.part holds23_19 0 3721 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_17 2954 1062) (Block.part data23_18 0 3449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2954 1062 (by decide +kernel)) (Block.ok.part holds23_18 0 3449 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_16 2483 1533) (Block.part data23_17 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 2483 1533 (by decide +kernel)) (Block.ok.part holds23_17 0 2954 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 2271 1744) (Block.part data23_16 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2271 1744 (by decide +kernel)) (Block.ok.part holds23_16 0 2483 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 2275 1741) (Block.part data23_15 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2275 1741 (by decide +kernel)) (Block.ok.part holds23_15 0 2271 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 2316 1700) (Block.part data23_14 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2316 1700 (by decide +kernel)) (Block.ok.part holds23_14 0 2275 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 2378 1637) (Block.part data23_13 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2378 1637 (by decide +kernel)) (Block.ok.part holds23_13 0 2316 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 2655 1361) (Block.part data23_12 0 2378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2655 1361 (by decide +kernel)) (Block.ok.part holds23_12 0 2378 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 2976 1040) (Block.part data23_11 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2976 1040 (by decide +kernel)) (Block.ok.part holds23_11 0 2655 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 3386 629) (Block.part data23_10 0 2976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3386 629 (by decide +kernel)) (Block.ok.part holds23_10 0 2976 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 3957 59) (Block.part data23_9 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 3957 59 (by decide +kernel)) (Block.ok.part holds23_9 0 3386 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.part data23_8 360 3597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_8 360 3597 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 843 3173) (Block.part data23_8 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 843 3173 (by decide +kernel)) (Block.ok.part holds23_8 0 360 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 1414 2601) (Block.part data23_7 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1414 2601 (by decide +kernel)) (Block.ok.part holds23_7 0 843 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2084 1932) (Block.part data23_6 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2084 1932 (by decide +kernel)) (Block.ok.part holds23_6 0 1414 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 2759 1257) (Block.part data23_5 0 2084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2759 1257 (by decide +kernel)) (Block.ok.part holds23_5 0 2084 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 3390 625) (Block.part data23_4 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3390 625 (by decide +kernel)) (Block.ok.part holds23_4 0 2759 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_3 117 3273)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 117 3273 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 856 3160) (Block.part data23_3 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 856 3160 (by decide +kernel)) (Block.ok.part holds23_3 0 117 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1664 2352) (Block.part data23_2 0 856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1664 2352 (by decide +kernel)) (Block.ok.part holds23_2 0 856 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2596 1419) (Block.part data23_1 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2596 1419 (by decide +kernel)) (Block.ok.part holds23_1 0 1664 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2596 (by decide +kernel))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_54 3646 356) data22_55)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 3646 356 (by decide +kernel)) holds22_55)

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_53 3225 776) (Block.part data22_54 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 3225 776 (by decide +kernel)) (Block.ok.part holds22_54 0 3646 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_52 2769 1233) (Block.part data22_53 0 3225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 2769 1233 (by decide +kernel)) (Block.ok.part holds22_53 0 3225 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_51 2302 1699) (Block.part data22_52 0 2769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 2302 1699 (by decide +kernel)) (Block.ok.part holds22_52 0 2769 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_50 1931 2071) (Block.part data22_51 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 1931 2071 (by decide +kernel)) (Block.ok.part holds22_51 0 2302 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_49 1657 2344) (Block.part data22_50 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 1657 2344 (by decide +kernel)) (Block.ok.part holds22_50 0 1931 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_48 1659 2343) (Block.part data22_49 0 1657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 1659 2343 (by decide +kernel)) (Block.ok.part holds22_49 0 1657 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_47 1750 2252) (Block.part data22_48 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 1750 2252 (by decide +kernel)) (Block.ok.part holds22_48 0 1659 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_46 1804 2197) (Block.part data22_47 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 1804 2197 (by decide +kernel)) (Block.ok.part holds22_47 0 1750 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_45 1716 2286) (Block.part data22_46 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 1716 2286 (by decide +kernel)) (Block.ok.part holds22_46 0 1804 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_44 1582 2419) (Block.part data22_45 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1582 2419 (by decide +kernel)) (Block.ok.part holds22_45 0 1716 (by decide +kernel)))
