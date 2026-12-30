module

public import PeakReview.Proofs.Edge16S067.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,401 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S067
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 2357 1600) (Block.part data19_6 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2357 1600 (by decide +kernel)) (Block.ok.part holds19_6 0 1634 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 2931 1027) (Block.part data19_5 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2931 1027 (by decide +kernel)) (Block.ok.part holds19_5 0 2357 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3532 425) (Block.part data19_4 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3532 425 (by decide +kernel)) (Block.ok.part holds19_4 0 2931 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.part data19_3 249 3283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 249 3283 (by decide +kernel))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 899 3059) (Block.part data19_3 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 899 3059 (by decide +kernel)) (Block.ok.part holds19_3 0 249 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1672 2285) (Block.part data19_2 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1672 2285 (by decide +kernel)) (Block.ok.part holds19_2 0 899 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2637 1320) (Block.part data19_1 0 1672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2637 1320 (by decide +kernel)) (Block.ok.part holds19_1 0 1672 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2637 (by decide +kernel))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 3195 648) data18_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3195 648 (by decide +kernel)) holds18_14)

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 2583 1260) (Block.part data18_13 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2583 1260 (by decide +kernel)) (Block.ok.part holds18_13 0 3195 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 2079 1764) (Block.part data18_12 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2079 1764 (by decide +kernel)) (Block.ok.part holds18_12 0 2583 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 1548 2295) (Block.part data18_11 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1548 2295 (by decide +kernel)) (Block.ok.part holds18_11 0 2079 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 1098 2745) (Block.part data18_10 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1098 2745 (by decide +kernel)) (Block.ok.part holds18_10 0 1548 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 793 3050) (Block.part data18_9 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 793 3050 (by decide +kernel)) (Block.ok.part holds18_9 0 1098 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 535 3307) (Block.part data18_8 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 535 3307 (by decide +kernel)) (Block.ok.part holds18_8 0 793 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 183 3660) (Block.part data18_7 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 183 3660 (by decide +kernel)) (Block.ok.part holds18_7 0 535 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3681 162) (Block.add data18_5 (Block.part data18_6 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3681 162 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 183 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3382 461) (Block.part data18_4 0 3681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3382 461 (by decide +kernel)) (Block.ok.part holds18_4 0 3681 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3198 645) (Block.part data18_3 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3198 645 (by decide +kernel)) (Block.ok.part holds18_3 0 3382 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3217 626) (Block.part data18_2 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3217 626 (by decide +kernel)) (Block.ok.part holds18_2 0 3198 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3418 424) (Block.part data18_1 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3418 424 (by decide +kernel)) (Block.ok.part holds18_1 0 3217 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3418 (by decide +kernel))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 2955 998) data17_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2955 998 (by decide +kernel)) holds17_13)

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2107 1846) (Block.part data17_12 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2107 1846 (by decide +kernel)) (Block.ok.part holds17_12 0 2955 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 1265 2687) (Block.part data17_11 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1265 2687 (by decide +kernel)) (Block.ok.part holds17_11 0 2107 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 610 3343) (Block.part data17_10 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 610 3343 (by decide +kernel)) (Block.ok.part holds17_10 0 1265 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 3767 185) (Block.add data17_8 (Block.part data17_9 0 610)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3767 185 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 610 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3172 781) (Block.part data17_7 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3172 781 (by decide +kernel)) (Block.ok.part holds17_7 0 3767 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2525 1428) (Block.part data17_6 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2525 1428 (by decide +kernel)) (Block.ok.part holds17_6 0 3172 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 1949 2004) (Block.part data17_5 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1949 2004 (by decide +kernel)) (Block.ok.part holds17_5 0 2525 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1393 2559) (Block.part data17_4 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1393 2559 (by decide +kernel)) (Block.ok.part holds17_4 0 1949 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 923 3030) (Block.part data17_3 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 923 3030 (by decide +kernel)) (Block.ok.part holds17_3 0 1393 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 539 3414) (Block.part data17_2 0 923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 539 3414 (by decide +kernel)) (Block.ok.part holds17_2 0 923 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 539 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 2888 1137) data16_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2888 1137 (by decide +kernel)) holds16_11)

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 1958 2067) (Block.part data16_10 0 2888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1958 2067 (by decide +kernel)) (Block.ok.part holds16_10 0 2888 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 1115 2910) (Block.part data16_9 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1115 2910 (by decide +kernel)) (Block.ok.part holds16_9 0 1958 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 116 3909) (Block.part data16_8 0 1115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 116 3909 (by decide +kernel)) (Block.ok.part holds16_8 0 1115 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3293 732) (Block.add data16_6 (Block.part data16_7 0 116)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3293 732 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 116 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2393 1632) (Block.part data16_5 0 3293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2393 1632 (by decide +kernel)) (Block.ok.part holds16_5 0 3293 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1687 2338) (Block.part data16_4 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1687 2338 (by decide +kernel)) (Block.ok.part holds16_4 0 2393 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 922 3103) (Block.part data16_3 0 1687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 922 3103 (by decide +kernel)) (Block.ok.part holds16_3 0 1687 (by decide +kernel)))
