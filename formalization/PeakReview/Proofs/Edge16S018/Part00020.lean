module

public import PeakReview.Proofs.Edge16S018.Part00013

/-! Terminal root 16. The kernel checks every transition on 169,073 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 1176 2841) (Block.part data25_3 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1176 2841 (by decide +kernel)) (Block.ok.part holds25_3 0 641 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1759 2258) (Block.part data25_2 0 1176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1759 2258 (by decide +kernel)) (Block.ok.part holds25_2 0 1176 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2746 1270) (Block.part data25_1 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2746 1270 (by decide +kernel)) (Block.ok.part holds25_1 0 1759 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2746 (by decide +kernel))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_43 3938 54) data24_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 3938 54 (by decide +kernel)) holds24_44)

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_42 3656 337) (Block.part data24_43 0 3938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 3656 337 (by decide +kernel)) (Block.ok.part holds24_43 0 3938 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_41 3401 591) (Block.part data24_42 0 3656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 3401 591 (by decide +kernel)) (Block.ok.part holds24_42 0 3656 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_40 3446 547) (Block.part data24_41 0 3401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 3446 547 (by decide +kernel)) (Block.ok.part holds24_41 0 3401 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_39 3470 522) (Block.part data24_40 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 3470 522 (by decide +kernel)) (Block.ok.part holds24_40 0 3446 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_38 3463 530) (Block.part data24_39 0 3470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 3463 530 (by decide +kernel)) (Block.ok.part holds24_39 0 3470 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_37 3484 508) (Block.part data24_38 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 3484 508 (by decide +kernel)) (Block.ok.part holds24_38 0 3463 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_36 3326 666) (Block.part data24_37 0 3484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 3326 666 (by decide +kernel)) (Block.ok.part holds24_37 0 3484 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_35 3128 865) (Block.part data24_36 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 3128 865 (by decide +kernel)) (Block.ok.part holds24_36 0 3326 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_34 3032 960) (Block.part data24_35 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 3032 960 (by decide +kernel)) (Block.ok.part holds24_35 0 3128 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_33 2748 1245) (Block.part data24_34 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 2748 1245 (by decide +kernel)) (Block.ok.part holds24_34 0 3032 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_32 2561 1431) (Block.part data24_33 0 2748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2561 1431 (by decide +kernel)) (Block.ok.part holds24_33 0 2748 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_31 2292 1701) (Block.part data24_32 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 2292 1701 (by decide +kernel)) (Block.ok.part holds24_32 0 2561 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_30 2022 1970) (Block.part data24_31 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 2022 1970 (by decide +kernel)) (Block.ok.part holds24_31 0 2292 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_29 1775 2218) (Block.part data24_30 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 1775 2218 (by decide +kernel)) (Block.ok.part holds24_30 0 2022 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_28 1479 2513) (Block.part data24_29 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 1479 2513 (by decide +kernel)) (Block.ok.part holds24_29 0 1775 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_27 1436 2556) (Block.part data24_28 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 1436 2556 (by decide +kernel)) (Block.ok.part holds24_28 0 1479 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_26 1193 2800) (Block.part data24_27 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 1193 2800 (by decide +kernel)) (Block.ok.part holds24_27 0 1436 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_25 739 3253) (Block.part data24_26 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 739 3253 (by decide +kernel)) (Block.ok.part holds24_26 0 1193 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_24 292 3701) (Block.part data24_25 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 292 3701 (by decide +kernel)) (Block.ok.part holds24_25 0 739 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_22 3956 37) (Block.add data24_23 (Block.part data24_24 0 292)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3956 37 (by decide +kernel)) (Block.ok.add holds24_23 (Block.ok.part holds24_24 0 292 (by decide +kernel))))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_21 3718 274) (Block.part data24_22 0 3956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3718 274 (by decide +kernel)) (Block.ok.part holds24_22 0 3956 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_20 3735 258) (Block.part data24_21 0 3718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 3735 258 (by decide +kernel)) (Block.ok.part holds24_21 0 3718 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_19 3624 368) (Block.part data24_20 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3624 368 (by decide +kernel)) (Block.ok.part holds24_20 0 3735 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_18 3493 499) (Block.part data24_19 0 3624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3493 499 (by decide +kernel)) (Block.ok.part holds24_19 0 3624 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_17 3323 670) (Block.part data24_18 0 3493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 3323 670 (by decide +kernel)) (Block.ok.part holds24_18 0 3493 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_16 3117 875) (Block.part data24_17 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3117 875 (by decide +kernel)) (Block.ok.part holds24_17 0 3323 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_15 3000 993) (Block.part data24_16 0 3117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3000 993 (by decide +kernel)) (Block.ok.part holds24_16 0 3117 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_14 2912 1080) (Block.part data24_15 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 2912 1080 (by decide +kernel)) (Block.ok.part holds24_15 0 3000 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_13 2876 1117) (Block.part data24_14 0 2912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 2876 1117 (by decide +kernel)) (Block.ok.part holds24_14 0 2912 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_12 3094 898) (Block.part data24_13 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3094 898 (by decide +kernel)) (Block.ok.part holds24_13 0 2876 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_11 3296 697) (Block.part data24_12 0 3094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3296 697 (by decide +kernel)) (Block.ok.part holds24_12 0 3094 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 3426 566) (Block.part data24_11 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3426 566 (by decide +kernel)) (Block.ok.part holds24_11 0 3296 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 3476 516) (Block.part data24_10 0 3426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3476 516 (by decide +kernel)) (Block.ok.part holds24_10 0 3426 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 3482 511) (Block.part data24_9 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3482 511 (by decide +kernel)) (Block.ok.part holds24_9 0 3476 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 3224 768) (Block.part data24_8 0 3482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3224 768 (by decide +kernel)) (Block.ok.part holds24_8 0 3482 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 2999 994) (Block.part data24_7 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2999 994 (by decide +kernel)) (Block.ok.part holds24_7 0 3224 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 2865 1127) (Block.part data24_6 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2865 1127 (by decide +kernel)) (Block.ok.part holds24_6 0 2999 (by decide +kernel)))
