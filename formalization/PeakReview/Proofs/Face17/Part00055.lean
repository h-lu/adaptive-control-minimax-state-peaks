module

public import PeakReview.Proofs.Face17.Part00048

/-! Terminal root 17. The kernel checks every transition on 146,568 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_0 : Block.ok 17 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 509))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 509 (by decide +kernel)))

theorem holds25_25 : Block.ok 17 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_27 3437 62) data26_28)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 3437 62 (by decide +kernel)) holds26_28)

theorem holds25_24 : Block.ok 17 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_26 3107 391) (Block.part data26_27 0 3437))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 3107 391 (by decide +kernel)) (Block.ok.part holds26_27 0 3437 (by decide +kernel)))

theorem holds25_23 : Block.ok 17 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_25 2642 857) (Block.part data26_26 0 3107))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 2642 857 (by decide +kernel)) (Block.ok.part holds26_26 0 3107 (by decide +kernel)))

theorem holds25_22 : Block.ok 17 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_24 2194 1305) (Block.part data26_25 0 2642))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 2194 1305 (by decide +kernel)) (Block.ok.part holds26_25 0 2642 (by decide +kernel)))

theorem holds25_21 : Block.ok 17 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_23 1732 1766) (Block.part data26_24 0 2194))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 1732 1766 (by decide +kernel)) (Block.ok.part holds26_24 0 2194 (by decide +kernel)))

theorem holds25_20 : Block.ok 17 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_22 1575 1924) (Block.part data26_23 0 1732))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 1575 1924 (by decide +kernel)) (Block.ok.part holds26_23 0 1732 (by decide +kernel)))

theorem holds25_19 : Block.ok 17 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_21 1308 2190) (Block.part data26_22 0 1575))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 1308 2190 (by decide +kernel)) (Block.ok.part holds26_22 0 1575 (by decide +kernel)))

theorem holds25_18 : Block.ok 17 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_20 1145 2354) (Block.part data26_21 0 1308))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 1145 2354 (by decide +kernel)) (Block.ok.part holds26_21 0 1308 (by decide +kernel)))

theorem holds25_17 : Block.ok 17 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_19 981 2518) (Block.part data26_20 0 1145))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 981 2518 (by decide +kernel)) (Block.ok.part holds26_20 0 1145 (by decide +kernel)))

theorem holds25_16 : Block.ok 17 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_18 707 2791) (Block.part data26_19 0 981))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 707 2791 (by decide +kernel)) (Block.ok.part holds26_19 0 981 (by decide +kernel)))

theorem holds25_15 : Block.ok 17 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_17 366 3133) (Block.part data26_18 0 707))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 366 3133 (by decide +kernel)) (Block.ok.part holds26_18 0 707 (by decide +kernel)))

theorem holds25_14 : Block.ok 17 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_15 3447 51) (Block.add data26_16 (Block.part data26_17 0 366)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 3447 51 (by decide +kernel)) (Block.ok.add holds26_16 (Block.ok.part holds26_17 0 366 (by decide +kernel))))

theorem holds25_13 : Block.ok 17 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_14 2994 505) (Block.part data26_15 0 3447))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2994 505 (by decide +kernel)) (Block.ok.part holds26_15 0 3447 (by decide +kernel)))

theorem holds25_12 : Block.ok 17 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_13 2632 866) (Block.part data26_14 0 2994))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 2632 866 (by decide +kernel)) (Block.ok.part holds26_14 0 2994 (by decide +kernel)))

theorem holds25_11 : Block.ok 17 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_12 2577 922) (Block.part data26_13 0 2632))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 2577 922 (by decide +kernel)) (Block.ok.part holds26_13 0 2632 (by decide +kernel)))

theorem holds25_10 : Block.ok 17 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_11 2282 1217) (Block.part data26_12 0 2577))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 2282 1217 (by decide +kernel)) (Block.ok.part holds26_12 0 2577 (by decide +kernel)))

theorem holds25_9 : Block.ok 17 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_10 1869 1629) (Block.part data26_11 0 2282))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1869 1629 (by decide +kernel)) (Block.ok.part holds26_11 0 2282 (by decide +kernel)))

theorem holds25_8 : Block.ok 17 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_9 1379 2120) (Block.part data26_10 0 1869))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 1379 2120 (by decide +kernel)) (Block.ok.part holds26_10 0 1869 (by decide +kernel)))

theorem holds25_7 : Block.ok 17 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_8 731 2768) (Block.part data26_9 0 1379))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 731 2768 (by decide +kernel)) (Block.ok.part holds26_9 0 1379 (by decide +kernel)))

theorem holds25_6 : Block.ok 17 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_7 163 3335) (Block.part data26_8 0 731))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 163 3335 (by decide +kernel)) (Block.ok.part holds26_8 0 731 (by decide +kernel)))

theorem holds25_5 : Block.ok 17 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_5 3081 417) (Block.add data26_6 (Block.part data26_7 0 163)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 3081 417 (by decide +kernel)) (Block.ok.add holds26_6 (Block.ok.part holds26_7 0 163 (by decide +kernel))))

theorem holds25_4 : Block.ok 17 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_4 2414 1085) (Block.part data26_5 0 3081))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2414 1085 (by decide +kernel)) (Block.ok.part holds26_5 0 3081 (by decide +kernel)))

theorem holds25_3 : Block.ok 17 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 1801 1698) (Block.part data26_4 0 2414))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1801 1698 (by decide +kernel)) (Block.ok.part holds26_4 0 2414 (by decide +kernel)))

theorem holds25_2 : Block.ok 17 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 1301 2197) (Block.part data26_3 0 1801))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1301 2197 (by decide +kernel)) (Block.ok.part holds26_3 0 1801 (by decide +kernel)))

theorem holds25_1 : Block.ok 17 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 720 2779) (Block.part data26_2 0 1301))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 720 2779 (by decide +kernel)) (Block.ok.part holds26_2 0 1301 (by decide +kernel)))

theorem holds25_0 : Block.ok 17 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 720))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 720 (by decide +kernel)))

theorem holds24_24 : Block.ok 17 data24_24 :=
  Block.pass (b := (Block.part data25_25 333 3165)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_25 333 3165 (by decide +kernel))

theorem holds24_23 : Block.ok 17 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_24 247 3251) (Block.part data25_25 0 333))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 247 3251 (by decide +kernel)) (Block.ok.part holds25_25 0 333 (by decide +kernel)))

theorem holds24_22 : Block.ok 17 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_23 90 3408) (Block.part data25_24 0 247))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 90 3408 (by decide +kernel)) (Block.ok.part holds25_24 0 247 (by decide +kernel)))

theorem holds24_21 : Block.ok 17 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_21 3376 122) (Block.add data25_22 (Block.part data25_23 0 90)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 3376 122 (by decide +kernel)) (Block.ok.add holds25_22 (Block.ok.part holds25_23 0 90 (by decide +kernel))))

theorem holds24_20 : Block.ok 17 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_20 3383 115) (Block.part data25_21 0 3376))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 3383 115 (by decide +kernel)) (Block.ok.part holds25_21 0 3376 (by decide +kernel)))

theorem holds24_19 : Block.ok 17 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_19 3454 44) (Block.part data25_20 0 3383))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 3454 44 (by decide +kernel)) (Block.ok.part holds25_20 0 3383 (by decide +kernel)))

theorem holds24_18 : Block.ok 17 data24_18 :=
  Block.pass (b := (Block.part data25_19 175 3279)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_19 175 3279 (by decide +kernel))

theorem holds24_17 : Block.ok 17 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_18 222 3276) (Block.part data25_19 0 175))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 222 3276 (by decide +kernel)) (Block.ok.part holds25_19 0 175 (by decide +kernel)))

theorem holds24_16 : Block.ok 17 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_17 175 3323) (Block.part data25_18 0 222))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 175 3323 (by decide +kernel)) (Block.ok.part holds25_18 0 222 (by decide +kernel)))

theorem holds24_15 : Block.ok 17 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_16 132 3366) (Block.part data25_17 0 175))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 132 3366 (by decide +kernel)) (Block.ok.part holds25_17 0 175 (by decide +kernel)))

theorem holds24_14 : Block.ok 17 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_14 3487 11) (Block.add data25_15 (Block.part data25_16 0 132)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3487 11 (by decide +kernel)) (Block.ok.add holds25_15 (Block.ok.part holds25_16 0 132 (by decide +kernel))))

theorem holds24_13 : Block.ok 17 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 3224 274) (Block.part data25_14 0 3487))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3224 274 (by decide +kernel)) (Block.ok.part holds25_14 0 3487 (by decide +kernel)))

theorem holds24_12 : Block.ok 17 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 2925 573) (Block.part data25_13 0 3224))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2925 573 (by decide +kernel)) (Block.ok.part holds25_13 0 3224 (by decide +kernel)))

theorem holds24_11 : Block.ok 17 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 2847 651) (Block.part data25_12 0 2925))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2847 651 (by decide +kernel)) (Block.ok.part holds25_12 0 2925 (by decide +kernel)))

theorem holds24_10 : Block.ok 17 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 3017 481) (Block.part data25_11 0 2847))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3017 481 (by decide +kernel)) (Block.ok.part holds25_11 0 2847 (by decide +kernel)))
