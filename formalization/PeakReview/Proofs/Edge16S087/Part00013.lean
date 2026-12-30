module

public import PeakReview.Proofs.Edge16S087.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,946 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S087
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.part data22_10 656 1784)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 656 1784 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_9 2584 1350) (Block.part data22_10 0 656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2584 1350 (by decide +kernel)) (Block.ok.part holds22_10 0 656 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_9 608 1976)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 608 1976 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_8 2606 1328) (Block.part data22_9 0 608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2606 1328 (by decide +kernel)) (Block.ok.part holds22_9 0 608 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_8 716 1890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 716 1890 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_7 2802 1132) (Block.part data22_8 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2802 1132 (by decide +kernel)) (Block.ok.part holds22_8 0 716 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_7 1009 1793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 1009 1793 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 2836 1098) (Block.part data22_7 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2836 1098 (by decide +kernel)) (Block.ok.part holds22_7 0 1009 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_6 552 2284)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 552 2284 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 2091 1842) (Block.part data22_6 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2091 1842 (by decide +kernel)) (Block.ok.part holds22_6 0 552 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 3566 368) (Block.part data22_5 0 2091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3566 368 (by decide +kernel)) (Block.ok.part holds22_5 0 2091 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 1075 2491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 1075 2491 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2305 1629) (Block.part data22_4 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2305 1629 (by decide +kernel)) (Block.ok.part holds22_4 0 1075 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3268 666) (Block.part data22_3 0 2305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3268 666 (by decide +kernel)) (Block.ok.part holds22_3 0 2305 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 289 2979)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 289 2979 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1373 2561) (Block.part data22_2 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1373 2561 (by decide +kernel)) (Block.ok.part holds22_2 0 289 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2584 1349) (Block.part data22_1 0 1373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2584 1349 (by decide +kernel)) (Block.ok.part holds22_1 0 1373 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2584 (by decide +kernel))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.part data21_18 1625 2258)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 1625 2258 (by decide +kernel))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_17 3083 800) (Block.part data21_18 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3083 800 (by decide +kernel)) (Block.ok.part holds21_18 0 1625 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.part data21_17 508 2575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_17 508 2575 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_16 1727 2156) (Block.part data21_17 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1727 2156 (by decide +kernel)) (Block.ok.part holds21_17 0 508 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_15 2836 1047) (Block.part data21_16 0 1727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2836 1047 (by decide +kernel)) (Block.ok.part holds21_16 0 1727 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_15 44 2792)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 44 2792 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 1239 2643) (Block.part data21_15 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1239 2643 (by decide +kernel)) (Block.ok.part holds21_15 0 44 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 2374 1509) (Block.part data21_14 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2374 1509 (by decide +kernel)) (Block.ok.part holds21_14 0 1239 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 3418 465) (Block.part data21_13 0 2374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3418 465 (by decide +kernel)) (Block.ok.part holds21_13 0 2374 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_12 619 2799)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 619 2799 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 1681 2202) (Block.part data21_12 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1681 2202 (by decide +kernel)) (Block.ok.part holds21_12 0 619 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 2621 1262) (Block.part data21_11 0 1681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2621 1262 (by decide +kernel)) (Block.ok.part holds21_11 0 1681 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 3570 312) (Block.part data21_10 0 2621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3570 312 (by decide +kernel)) (Block.ok.part holds21_10 0 2621 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_9 564 3006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 564 3006 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 1252 2631) (Block.part data21_9 0 564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1252 2631 (by decide +kernel)) (Block.ok.part holds21_9 0 564 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 1938 1945) (Block.part data21_8 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1938 1945 (by decide +kernel)) (Block.ok.part holds21_8 0 1252 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 2594 1289) (Block.part data21_7 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2594 1289 (by decide +kernel)) (Block.ok.part holds21_7 0 1938 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 3223 660) (Block.part data21_6 0 2594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3223 660 (by decide +kernel)) (Block.ok.part holds21_6 0 2594 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_5 67 3156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 67 3156 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 678 3204) (Block.part data21_5 0 67))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 678 3204 (by decide +kernel)) (Block.ok.part holds21_5 0 67 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1248 2635) (Block.part data21_4 0 678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1248 2635 (by decide +kernel)) (Block.ok.part holds21_4 0 678 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1845 2038) (Block.part data21_3 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1845 2038 (by decide +kernel)) (Block.ok.part holds21_3 0 1248 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2534 1349) (Block.part data21_2 0 1845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2534 1349 (by decide +kernel)) (Block.ok.part holds21_2 0 1845 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3232 650) (Block.part data21_1 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3232 650 (by decide +kernel)) (Block.ok.part holds21_1 0 2534 (by decide +kernel)))
