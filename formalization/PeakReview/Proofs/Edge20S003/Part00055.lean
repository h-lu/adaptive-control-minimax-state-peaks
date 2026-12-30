module

public import PeakReview.Proofs.Edge20S003.Part00048

/-! Terminal root 20. The kernel checks every transition on 163,459 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_6 3288 743) (Block.part data12_7 0 3282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 3288 743 (by decide +kernel)) (Block.ok.part holds12_7 0 3282 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_5 3190 842) (Block.part data12_6 0 3288))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3190 842 (by decide +kernel)) (Block.ok.part holds12_6 0 3288 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_4 3306 725) (Block.part data12_5 0 3190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3306 725 (by decide +kernel)) (Block.ok.part holds12_5 0 3190 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_3 3514 518) (Block.part data12_4 0 3306))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 3514 518 (by decide +kernel)) (Block.ok.part holds12_4 0 3306 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 3679 352) (Block.part data12_3 0 3514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3679 352 (by decide +kernel)) (Block.ok.part holds12_3 0 3514 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3755 277) (Block.part data12_2 0 3679))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3755 277 (by decide +kernel)) (Block.ok.part holds12_2 0 3679 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3725 306) (Block.part data12_1 0 3755))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3725 306 (by decide +kernel)) (Block.ok.part holds12_1 0 3755 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3725)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3725 (by decide +kernel))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.part data11_17 13 3807)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_17 13 3807 (by decide +kernel))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_16 12 3807) (Block.part data11_17 0 13))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 12 3807 (by decide +kernel)) (Block.ok.part holds11_17 0 13 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_14 3764 55) (Block.add data11_15 (Block.part data11_16 0 12)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 3764 55 (by decide +kernel)) (Block.ok.add holds11_15 (Block.ok.part holds11_16 0 12 (by decide +kernel))))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 3787 32) (Block.part data11_14 0 3764))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 3787 32 (by decide +kernel)) (Block.ok.part holds11_14 0 3764 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 3734 85) (Block.part data11_13 0 3787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3734 85 (by decide +kernel)) (Block.ok.part holds11_13 0 3787 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 3741 79) (Block.part data11_12 0 3734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3741 79 (by decide +kernel)) (Block.ok.part holds11_12 0 3734 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 3775 44) (Block.part data11_11 0 3741))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3775 44 (by decide +kernel)) (Block.ok.part holds11_11 0 3741 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 3690 129) (Block.part data11_10 0 3775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3690 129 (by decide +kernel)) (Block.ok.part holds11_10 0 3775 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3537 282) (Block.part data11_9 0 3690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3537 282 (by decide +kernel)) (Block.ok.part holds11_9 0 3690 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3483 336) (Block.part data11_8 0 3537))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3483 336 (by decide +kernel)) (Block.ok.part holds11_8 0 3537 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3544 275) (Block.part data11_7 0 3483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3544 275 (by decide +kernel)) (Block.ok.part holds11_7 0 3483 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3494 326) (Block.part data11_6 0 3544))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3494 326 (by decide +kernel)) (Block.ok.part holds11_6 0 3544 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3462 357) (Block.part data11_5 0 3494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3462 357 (by decide +kernel)) (Block.ok.part holds11_5 0 3494 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3525 294) (Block.part data11_4 0 3462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3525 294 (by decide +kernel)) (Block.ok.part holds11_4 0 3462 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3674 145) (Block.part data11_3 0 3525))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3674 145 (by decide +kernel)) (Block.ok.part holds11_3 0 3525 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3700 119) (Block.part data11_2 0 3674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3700 119 (by decide +kernel)) (Block.ok.part holds11_2 0 3674 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3702 117) (Block.part data11_1 0 3700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3702 117 (by decide +kernel)) (Block.ok.part holds11_1 0 3700 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3702 (by decide +kernel))

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_16 3971 1) data10_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 3971 1 (by decide +kernel)) holds10_17)

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_15 3944 29) (Block.part data10_16 0 3971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3944 29 (by decide +kernel)) (Block.ok.part holds10_16 0 3971 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.part data10_15 78 3866)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 78 3866 (by decide +kernel))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_14 86 3886) (Block.part data10_15 0 78))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 86 3886 (by decide +kernel)) (Block.ok.part holds10_15 0 78 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_13 151 3822) (Block.part data10_14 0 86))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 151 3822 (by decide +kernel)) (Block.ok.part holds10_14 0 86 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_11 3953 20) (Block.add data10_12 (Block.part data10_13 0 151)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3953 20 (by decide +kernel)) (Block.ok.add holds10_12 (Block.ok.part holds10_13 0 151 (by decide +kernel))))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_10 3716 256) (Block.part data10_11 0 3953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3716 256 (by decide +kernel)) (Block.ok.part holds10_11 0 3953 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_9 3448 524) (Block.part data10_10 0 3716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3448 524 (by decide +kernel)) (Block.ok.part holds10_10 0 3716 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_8 3170 803) (Block.part data10_9 0 3448))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3170 803 (by decide +kernel)) (Block.ok.part holds10_9 0 3448 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 2851 1121) (Block.part data10_8 0 3170))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2851 1121 (by decide +kernel)) (Block.ok.part holds10_8 0 3170 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 2808 1165) (Block.part data10_7 0 2851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2808 1165 (by decide +kernel)) (Block.ok.part holds10_7 0 2851 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 2881 1091) (Block.part data10_6 0 2808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2881 1091 (by decide +kernel)) (Block.ok.part holds10_6 0 2808 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 2951 1022) (Block.part data10_5 0 2881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2951 1022 (by decide +kernel)) (Block.ok.part holds10_5 0 2881 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3080 892) (Block.part data10_4 0 2951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3080 892 (by decide +kernel)) (Block.ok.part holds10_4 0 2951 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3271 702) (Block.part data10_3 0 3080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3271 702 (by decide +kernel)) (Block.ok.part holds10_3 0 3080 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3468 504) (Block.part data10_2 0 3271))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3468 504 (by decide +kernel)) (Block.ok.part holds10_2 0 3271 (by decide +kernel)))
