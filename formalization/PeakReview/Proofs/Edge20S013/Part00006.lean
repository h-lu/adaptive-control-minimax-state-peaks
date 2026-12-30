module

public import PeakReview.Proofs.Edge20S013S000.Part00003
public import PeakReview.Proofs.Edge20S013S001.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S013.Data

/-! Terminal root 20. The kernel checks every transition on 167,284 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds22_20 : Block.ok 20 data22_20 :=
  Block.pass (b := (Block.part Edge20S013S001.data0_7 1604 2384)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S013S001.holds0_7 1604 2384 (by decide +kernel))

theorem holds22_19 : Block.ok 20 data22_19 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_6 3091 896) (Block.part Edge20S013S001.data0_7 0 1604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_6 3091 896 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_7 0 1604 (by decide +kernel)))

theorem holds22_18 : Block.ok 20 data22_18 :=
  Block.pass (b := (Block.part Edge20S013S001.data0_6 45 3046)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S013S001.holds0_6 45 3046 (by decide +kernel))

theorem holds22_17 : Block.ok 20 data22_17 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_5 1059 2929) (Block.part Edge20S013S001.data0_6 0 45))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_5 1059 2929 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_6 0 45 (by decide +kernel)))

theorem holds22_16 : Block.ok 20 data22_16 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_4 1839 2148) (Block.part Edge20S013S001.data0_5 0 1059))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_4 1839 2148 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_5 0 1059 (by decide +kernel)))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_3 2929 1059) (Block.part Edge20S013S001.data0_4 0 1839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_3 2929 1059 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_4 0 1839 (by decide +kernel)))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.part Edge20S013S001.data0_3 24 2905)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S013S001.holds0_3 24 2905 (by decide +kernel))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_2 1451 2536) (Block.part Edge20S013S001.data0_3 0 24))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_2 1451 2536 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_3 0 24 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_1 2675 1313) (Block.part Edge20S013S001.data0_2 0 1451))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_1 2675 1313 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_2 0 1451 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S001.data0_0 3070 917) (Block.part Edge20S013S001.data0_1 0 2675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S001.holds0_0 3070 917 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_1 0 2675 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_7 3249 739) (Block.part Edge20S013S001.data0_0 0 3070))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_7 3249 739 (by decide +kernel)) (Block.ok.part Edge20S013S001.holds0_0 0 3070 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_6 3400 587) (Block.part Edge20S013S000.data0_7 0 3249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_6 3400 587 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_7 0 3249 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_5 3803 185) (Block.part Edge20S013S000.data0_6 0 3400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_5 3803 185 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_6 0 3400 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.part Edge20S013S000.data0_5 595 3208)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S013S000.holds0_5 595 3208 (by decide +kernel))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_4 1441 2546) (Block.part Edge20S013S000.data0_5 0 595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_4 1441 2546 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_5 0 595 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_3 2476 1512) (Block.part Edge20S013S000.data0_4 0 1441))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_3 2476 1512 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_4 0 1441 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_2 3844 143) (Block.part Edge20S013S000.data0_3 0 2476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_2 3844 143 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_3 0 2476 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.part Edge20S013S000.data0_2 1426 2418)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S013S000.holds0_2 1426 2418 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_1 2722 1266) (Block.part Edge20S013S000.data0_2 0 1426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_1 2722 1266 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_2 0 1426 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part Edge20S013S000.data0_0 3460 527) (Block.part Edge20S013S000.data0_1 0 2722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S013S000.holds0_0 3460 527 (by decide +kernel)) (Block.ok.part Edge20S013S000.holds0_1 0 2722 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part Edge20S013S000.data0_0 0 3460)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S013S000.holds0_0 0 3460 (by decide +kernel))

theorem holds21_25 : Block.ok 20 data21_25 :=
  Block.pass (b := (Block.part data22_20 1441 2542)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 1441 2542 (by decide +kernel))

theorem holds21_24 : Block.ok 20 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 2990 993) (Block.part data22_20 0 1441))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2990 993 (by decide +kernel)) (Block.ok.part holds22_20 0 1441 (by decide +kernel)))

theorem holds21_23 : Block.ok 20 data21_23 :=
  Block.pass (b := (Block.part data22_19 586 2404)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_19 586 2404 (by decide +kernel))

theorem holds21_22 : Block.ok 20 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 1638 2344) (Block.part data22_19 0 586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1638 2344 (by decide +kernel)) (Block.ok.part holds22_19 0 586 (by decide +kernel)))

theorem holds21_21 : Block.ok 20 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 2275 1708) (Block.part data22_18 0 1638))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2275 1708 (by decide +kernel)) (Block.ok.part holds22_18 0 1638 (by decide +kernel)))

theorem holds21_20 : Block.ok 20 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 2888 1095) (Block.part data22_17 0 2275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2888 1095 (by decide +kernel)) (Block.ok.part holds22_17 0 2275 (by decide +kernel)))

theorem holds21_19 : Block.ok 20 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 3523 459) (Block.part data22_16 0 2888))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3523 459 (by decide +kernel)) (Block.ok.part holds22_16 0 2888 (by decide +kernel)))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.part data22_15 46 3477)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 46 3477 (by decide +kernel))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 614 3369) (Block.part data22_15 0 46))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 614 3369 (by decide +kernel)) (Block.ok.part holds22_15 0 46 (by decide +kernel)))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 1331 2651) (Block.part data22_14 0 614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1331 2651 (by decide +kernel)) (Block.ok.part holds22_14 0 614 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 2317 1666) (Block.part data22_13 0 1331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2317 1666 (by decide +kernel)) (Block.ok.part holds22_13 0 1331 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 2953 1030) (Block.part data22_12 0 2317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2953 1030 (by decide +kernel)) (Block.ok.part holds22_12 0 2317 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 3372 610) (Block.part data22_11 0 2953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3372 610 (by decide +kernel)) (Block.ok.part holds22_11 0 2953 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 3640 343) (Block.part data22_10 0 3372))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3640 343 (by decide +kernel)) (Block.ok.part holds22_10 0 3372 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 3925 58) (Block.part data22_9 0 3640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3925 58 (by decide +kernel)) (Block.ok.part holds22_9 0 3640 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.part data22_8 313 3612)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 313 3612 (by decide +kernel))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 786 3196) (Block.part data22_8 0 313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 786 3196 (by decide +kernel)) (Block.ok.part holds22_8 0 313 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 1205 2778) (Block.part data22_7 0 786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1205 2778 (by decide +kernel)) (Block.ok.part holds22_7 0 786 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 1732 2250) (Block.part data22_6 0 1205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1732 2250 (by decide +kernel)) (Block.ok.part holds22_6 0 1205 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2354 1629) (Block.part data22_5 0 1732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2354 1629 (by decide +kernel)) (Block.ok.part holds22_5 0 1732 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 3258 725) (Block.part data22_4 0 2354))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3258 725 (by decide +kernel)) (Block.ok.part holds22_4 0 2354 (by decide +kernel)))
