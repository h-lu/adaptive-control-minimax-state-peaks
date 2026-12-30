module

public import PeakReview.Proofs.Edge20S004.Part00020

/-! Terminal root 20. The kernel checks every transition on 166,565 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.part data20_7 1090 2413)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 1090 2413 (by decide +kernel))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 2253 1612) (Block.part data20_7 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2253 1612 (by decide +kernel)) (Block.ok.part holds20_7 0 1090 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 3145 721) (Block.part data20_6 0 2253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3145 721 (by decide +kernel)) (Block.ok.part holds20_6 0 2253 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.part data20_5 295 2850)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 295 2850 (by decide +kernel))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 1182 2683) (Block.part data20_5 0 295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1182 2683 (by decide +kernel)) (Block.ok.part holds20_5 0 295 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2117 1748) (Block.part data20_4 0 1182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2117 1748 (by decide +kernel)) (Block.ok.part holds20_4 0 1182 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 3001 864) (Block.part data20_3 0 2117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3001 864 (by decide +kernel)) (Block.ok.part holds20_3 0 2117 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 166 2835)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 166 2835 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1202 2663) (Block.part data20_2 0 166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1202 2663 (by decide +kernel)) (Block.ok.part holds20_2 0 166 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2358 1507) (Block.part data20_1 0 1202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2358 1507 (by decide +kernel)) (Block.ok.part holds20_1 0 1202 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2358)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2358 (by decide +kernel))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_25 3899 87) data19_26)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3899 87 (by decide +kernel)) holds19_26)

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_24 3885 101) (Block.part data19_25 0 3899))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3885 101 (by decide +kernel)) (Block.ok.part holds19_25 0 3899 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_23 3752 234) (Block.part data19_24 0 3885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3752 234 (by decide +kernel)) (Block.ok.part holds19_24 0 3885 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_22 3804 182) (Block.part data19_23 0 3752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3804 182 (by decide +kernel)) (Block.ok.part holds19_23 0 3752 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_21 3698 288) (Block.part data19_22 0 3804))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3698 288 (by decide +kernel)) (Block.ok.part holds19_22 0 3804 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_20 3632 355) (Block.part data19_21 0 3698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3632 355 (by decide +kernel)) (Block.ok.part holds19_21 0 3698 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_19 3775 211) (Block.part data19_20 0 3632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3775 211 (by decide +kernel)) (Block.ok.part holds19_20 0 3632 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_18 3961 25) (Block.part data19_19 0 3775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3961 25 (by decide +kernel)) (Block.ok.part holds19_19 0 3775 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.part data19_18 204 3757)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_18 204 3757 (by decide +kernel))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_17 360 3626) (Block.part data19_18 0 204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 360 3626 (by decide +kernel)) (Block.ok.part holds19_18 0 204 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 539 3447) (Block.part data19_17 0 360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 539 3447 (by decide +kernel)) (Block.ok.part holds19_17 0 360 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_15 692 3294) (Block.part data19_16 0 539))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 692 3294 (by decide +kernel)) (Block.ok.part holds19_16 0 539 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_14 974 3012) (Block.part data19_15 0 692))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 974 3012 (by decide +kernel)) (Block.ok.part holds19_15 0 692 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 1282 2705) (Block.part data19_14 0 974))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1282 2705 (by decide +kernel)) (Block.ok.part holds19_14 0 974 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 1658 2328) (Block.part data19_13 0 1282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1658 2328 (by decide +kernel)) (Block.ok.part holds19_13 0 1282 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_11 2406 1580) (Block.part data19_12 0 1658))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2406 1580 (by decide +kernel)) (Block.ok.part holds19_12 0 1658 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_10 3567 419) (Block.part data19_11 0 2406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3567 419 (by decide +kernel)) (Block.ok.part holds19_11 0 2406 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.part data19_10 685 2882)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 685 2882 (by decide +kernel))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_9 1699 2287) (Block.part data19_10 0 685))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1699 2287 (by decide +kernel)) (Block.ok.part holds19_10 0 685 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_8 2686 1300) (Block.part data19_9 0 1699))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2686 1300 (by decide +kernel)) (Block.ok.part holds19_9 0 1699 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 3580 406) (Block.part data19_8 0 2686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3580 406 (by decide +kernel)) (Block.ok.part holds19_8 0 2686 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.part data19_7 350 3230)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_7 350 3230 (by decide +kernel))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 1093 2894) (Block.part data19_7 0 350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1093 2894 (by decide +kernel)) (Block.ok.part holds19_7 0 350 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1761 2225) (Block.part data19_6 0 1093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1761 2225 (by decide +kernel)) (Block.ok.part holds19_6 0 1093 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 2611 1375) (Block.part data19_5 0 1761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2611 1375 (by decide +kernel)) (Block.ok.part holds19_5 0 1761 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3343 643) (Block.part data19_4 0 2611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3343 643 (by decide +kernel)) (Block.ok.part holds19_4 0 2611 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.part data19_3 106 3237)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 106 3237 (by decide +kernel))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 886 3100) (Block.part data19_3 0 106))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 886 3100 (by decide +kernel)) (Block.ok.part holds19_3 0 106 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1802 2184) (Block.part data19_2 0 886))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1802 2184 (by decide +kernel)) (Block.ok.part holds19_2 0 886 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2863 1123) (Block.part data19_1 0 1802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2863 1123 (by decide +kernel)) (Block.ok.part holds19_1 0 1802 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2863)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2863 (by decide +kernel))
