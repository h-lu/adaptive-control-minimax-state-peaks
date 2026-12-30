module

public import PeakReview.Proofs.Edge16S099.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,313 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2847 1124) (Block.part data18_11 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2847 1124 (by decide +kernel)) (Block.ok.part holds18_11 0 3239 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 2636 1335) (Block.part data18_10 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2636 1335 (by decide +kernel)) (Block.ok.part holds18_10 0 2847 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 2351 1621) (Block.part data18_9 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2351 1621 (by decide +kernel)) (Block.ok.part holds18_9 0 2636 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 2007 1964) (Block.part data18_8 0 2351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2007 1964 (by decide +kernel)) (Block.ok.part holds18_8 0 2351 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 1754 2217) (Block.part data18_7 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1754 2217 (by decide +kernel)) (Block.ok.part holds18_7 0 2007 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 1342 2629) (Block.part data18_6 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1342 2629 (by decide +kernel)) (Block.ok.part holds18_6 0 1754 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 968 3004) (Block.part data18_5 0 1342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 968 3004 (by decide +kernel)) (Block.ok.part holds18_5 0 1342 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 646 3325) (Block.part data18_4 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 646 3325 (by decide +kernel)) (Block.ok.part holds18_4 0 968 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 432 3539) (Block.part data18_3 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 432 3539 (by decide +kernel)) (Block.ok.part holds18_3 0 646 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 213 3758) (Block.part data18_2 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 213 3758 (by decide +kernel)) (Block.ok.part holds18_2 0 432 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 213 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_24 3175 843) data17_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3175 843 (by decide +kernel)) holds17_25)

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 2139 1879) (Block.part data17_24 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2139 1879 (by decide +kernel)) (Block.ok.part holds17_24 0 3175 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 1050 2969) (Block.part data17_23 0 2139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1050 2969 (by decide +kernel)) (Block.ok.part holds17_23 0 2139 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 3 4015) (Block.part data17_22 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3 4015 (by decide +kernel)) (Block.ok.part holds17_22 0 1050 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 2896 1123) (Block.add data17_20 (Block.part data17_21 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2896 1123 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 3 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 1848 2170) (Block.part data17_19 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1848 2170 (by decide +kernel)) (Block.ok.part holds17_19 0 2896 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 782 3236) (Block.part data17_18 0 1848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 782 3236 (by decide +kernel)) (Block.ok.part holds17_18 0 1848 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 3814 204) (Block.add data17_16 (Block.part data17_17 0 782)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 3814 204 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 782 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 2793 1225) (Block.part data17_15 0 3814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2793 1225 (by decide +kernel)) (Block.ok.part holds17_15 0 3814 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 1773 2245) (Block.part data17_14 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1773 2245 (by decide +kernel)) (Block.ok.part holds17_14 0 2793 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 847 3172) (Block.part data17_13 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 847 3172 (by decide +kernel)) (Block.ok.part holds17_13 0 1773 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 3906 112) (Block.add data17_11 (Block.part data17_12 0 847)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3906 112 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 847 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 2950 1069) (Block.part data17_10 0 3906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2950 1069 (by decide +kernel)) (Block.ok.part holds17_10 0 3906 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2012 2006) (Block.part data17_9 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2012 2006 (by decide +kernel)) (Block.ok.part holds17_9 0 2950 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1100 2918) (Block.part data17_8 0 2012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1100 2918 (by decide +kernel)) (Block.ok.part holds17_8 0 2012 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 127 3892) (Block.part data17_7 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 127 3892 (by decide +kernel)) (Block.ok.part holds17_7 0 1100 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3215 803) (Block.add data17_5 (Block.part data17_6 0 127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3215 803 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 127 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2308 1711) (Block.part data17_4 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2308 1711 (by decide +kernel)) (Block.ok.part holds17_4 0 3215 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1506 2512) (Block.part data17_3 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1506 2512 (by decide +kernel)) (Block.ok.part holds17_3 0 2308 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 762 3256) (Block.part data17_2 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 762 3256 (by decide +kernel)) (Block.ok.part holds17_2 0 1506 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 762 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_19 3082 950) data16_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3082 950 (by decide +kernel)) holds16_20)

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_18 2076 1956) (Block.part data16_19 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2076 1956 (by decide +kernel)) (Block.ok.part holds16_19 0 3082 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_17 1157 2875) (Block.part data16_18 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1157 2875 (by decide +kernel)) (Block.ok.part holds16_18 0 2076 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 202 3829) (Block.part data16_17 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 202 3829 (by decide +kernel)) (Block.ok.part holds16_17 0 1157 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_14 3299 733) (Block.add data16_15 (Block.part data16_16 0 202)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3299 733 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 202 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 2272 1760) (Block.part data16_14 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2272 1760 (by decide +kernel)) (Block.ok.part holds16_14 0 3299 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 1406 2625) (Block.part data16_13 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1406 2625 (by decide +kernel)) (Block.ok.part holds16_13 0 2272 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 457 3575) (Block.part data16_12 0 1406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 457 3575 (by decide +kernel)) (Block.ok.part holds16_12 0 1406 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 3613 419) (Block.add data16_10 (Block.part data16_11 0 457)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3613 419 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 457 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 2492 1539) (Block.part data16_9 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2492 1539 (by decide +kernel)) (Block.ok.part holds16_9 0 3613 (by decide +kernel)))
