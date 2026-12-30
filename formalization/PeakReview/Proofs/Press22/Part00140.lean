module

public import PeakReview.Proofs.Press22.Part00134

/-! Terminal root 22. The kernel checks every transition on 145,357 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_15 : Block.ok 22 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_17 2711 1367) (Block.part data24_18 0 3262))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 2711 1367 (by decide +kernel)) (Block.ok.part holds24_18 0 3262 (by decide +kernel)))

theorem holds23_14 : Block.ok 22 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_16 2116 1962) (Block.part data24_17 0 2711))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 2116 1962 (by decide +kernel)) (Block.ok.part holds24_17 0 2711 (by decide +kernel)))

theorem holds23_13 : Block.ok 22 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_15 1459 2619) (Block.part data24_16 0 2116))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1459 2619 (by decide +kernel)) (Block.ok.part holds24_16 0 2116 (by decide +kernel)))

theorem holds23_12 : Block.ok 22 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_14 830 3248) (Block.part data24_15 0 1459))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 830 3248 (by decide +kernel)) (Block.ok.part holds24_15 0 1459 (by decide +kernel)))

theorem holds23_11 : Block.ok 22 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_13 393 3685) (Block.part data24_14 0 830))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 393 3685 (by decide +kernel)) (Block.ok.part holds24_14 0 830 (by decide +kernel)))

theorem holds23_10 : Block.ok 22 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_11 3888 190) (Block.add data24_12 (Block.part data24_13 0 393)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3888 190 (by decide +kernel)) (Block.ok.add holds24_12 (Block.ok.part holds24_13 0 393 (by decide +kernel))))

theorem holds23_9 : Block.ok 22 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_10 3051 1027) (Block.part data24_11 0 3888))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3051 1027 (by decide +kernel)) (Block.ok.part holds24_11 0 3888 (by decide +kernel)))

theorem holds23_8 : Block.ok 22 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_9 2356 1722) (Block.part data24_10 0 3051))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2356 1722 (by decide +kernel)) (Block.ok.part holds24_10 0 3051 (by decide +kernel)))

theorem holds23_7 : Block.ok 22 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_8 1580 2498) (Block.part data24_9 0 2356))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1580 2498 (by decide +kernel)) (Block.ok.part holds24_9 0 2356 (by decide +kernel)))

theorem holds23_6 : Block.ok 22 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_7 896 3182) (Block.part data24_8 0 1580))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 896 3182 (by decide +kernel)) (Block.ok.part holds24_8 0 1580 (by decide +kernel)))

theorem holds23_5 : Block.ok 22 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_6 170 3908) (Block.part data24_7 0 896))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 170 3908 (by decide +kernel)) (Block.ok.part holds24_7 0 896 (by decide +kernel)))

theorem holds23_4 : Block.ok 22 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 3582 496) (Block.add data24_5 (Block.part data24_6 0 170)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3582 496 (by decide +kernel)) (Block.ok.add holds24_5 (Block.ok.part holds24_6 0 170 (by decide +kernel))))

theorem holds23_3 : Block.ok 22 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 2751 1327) (Block.part data24_4 0 3582))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2751 1327 (by decide +kernel)) (Block.ok.part holds24_4 0 3582 (by decide +kernel)))

theorem holds23_2 : Block.ok 22 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 1968 2110) (Block.part data24_3 0 2751))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1968 2110 (by decide +kernel)) (Block.ok.part holds24_3 0 2751 (by decide +kernel)))

theorem holds23_1 : Block.ok 22 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 1052 3026) (Block.part data24_2 0 1968))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1052 3026 (by decide +kernel)) (Block.ok.part holds24_2 0 1968 (by decide +kernel)))

theorem holds23_0 : Block.ok 22 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 1052))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 1052 (by decide +kernel)))

theorem holds22_22 : Block.ok 22 data22_22 :=
  Block.pass (b := (Block.part data23_21 1087 2904)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_21 1087 2904 (by decide +kernel))

theorem holds22_21 : Block.ok 22 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 1863 2127) (Block.part data23_21 0 1087))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1863 2127 (by decide +kernel)) (Block.ok.part holds23_21 0 1087 (by decide +kernel)))

theorem holds22_20 : Block.ok 22 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 2447 1543) (Block.part data23_20 0 1863))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2447 1543 (by decide +kernel)) (Block.ok.part holds23_20 0 1863 (by decide +kernel)))

theorem holds22_19 : Block.ok 22 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 2796 1194) (Block.part data23_19 0 2447))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2796 1194 (by decide +kernel)) (Block.ok.part holds23_19 0 2447 (by decide +kernel)))

theorem holds22_18 : Block.ok 22 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 2988 1002) (Block.part data23_18 0 2796))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2988 1002 (by decide +kernel)) (Block.ok.part holds23_18 0 2796 (by decide +kernel)))

theorem holds22_17 : Block.ok 22 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 3115 876) (Block.part data23_17 0 2988))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3115 876 (by decide +kernel)) (Block.ok.part holds23_17 0 2988 (by decide +kernel)))

theorem holds22_16 : Block.ok 22 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 3466 524) (Block.part data23_16 0 3115))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3466 524 (by decide +kernel)) (Block.ok.part holds23_16 0 3115 (by decide +kernel)))

theorem holds22_15 : Block.ok 22 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 3889 101) (Block.part data23_15 0 3466))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3889 101 (by decide +kernel)) (Block.ok.part holds23_15 0 3466 (by decide +kernel)))

theorem holds22_14 : Block.ok 22 data22_14 :=
  Block.pass (b := (Block.part data23_14 105 3784)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_14 105 3784 (by decide +kernel))

theorem holds22_13 : Block.ok 22 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_13 299 3691) (Block.part data23_14 0 105))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 299 3691 (by decide +kernel)) (Block.ok.part holds23_14 0 105 (by decide +kernel)))

theorem holds22_12 : Block.ok 22 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_12 685 3305) (Block.part data23_13 0 299))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 685 3305 (by decide +kernel)) (Block.ok.part holds23_13 0 299 (by decide +kernel)))

theorem holds22_11 : Block.ok 22 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_11 729 3261) (Block.part data23_12 0 685))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 729 3261 (by decide +kernel)) (Block.ok.part holds23_12 0 685 (by decide +kernel)))

theorem holds22_10 : Block.ok 22 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_10 772 3219) (Block.part data23_11 0 729))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 772 3219 (by decide +kernel)) (Block.ok.part holds23_11 0 729 (by decide +kernel)))

theorem holds22_9 : Block.ok 22 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_9 830 3160) (Block.part data23_10 0 772))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 830 3160 (by decide +kernel)) (Block.ok.part holds23_10 0 772 (by decide +kernel)))

theorem holds22_8 : Block.ok 22 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_8 679 3311) (Block.part data23_9 0 830))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 679 3311 (by decide +kernel)) (Block.ok.part holds23_9 0 830 (by decide +kernel)))

theorem holds22_7 : Block.ok 22 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_7 706 3284) (Block.part data23_8 0 679))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 706 3284 (by decide +kernel)) (Block.ok.part holds23_8 0 679 (by decide +kernel)))

theorem holds22_6 : Block.ok 22 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_6 489 3501) (Block.part data23_7 0 706))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 489 3501 (by decide +kernel)) (Block.ok.part holds23_7 0 706 (by decide +kernel)))

theorem holds22_5 : Block.ok 22 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_5 274 3717) (Block.part data23_6 0 489))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 274 3717 (by decide +kernel)) (Block.ok.part holds23_6 0 489 (by decide +kernel)))

theorem holds22_4 : Block.ok 22 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_4 351 3639) (Block.part data23_5 0 274))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 351 3639 (by decide +kernel)) (Block.ok.part holds23_5 0 274 (by decide +kernel)))

theorem holds22_3 : Block.ok 22 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_3 303 3687) (Block.part data23_4 0 351))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 303 3687 (by decide +kernel)) (Block.ok.part holds23_4 0 351 (by decide +kernel)))
