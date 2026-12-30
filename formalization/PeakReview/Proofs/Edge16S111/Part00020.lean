module

public import PeakReview.Proofs.Edge16S111.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,228 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_30 2831 1190) (Block.part data26_31 0 3479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 2831 1190 (by decide +kernel)) (Block.ok.part holds26_31 0 3479 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_29 2194 1827) (Block.part data26_30 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 2194 1827 (by decide +kernel)) (Block.ok.part holds26_30 0 2831 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part data26_28 1512 2510) (Block.part data26_29 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 1512 2510 (by decide +kernel)) (Block.ok.part holds26_29 0 2194 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_27 672 3349) (Block.part data26_28 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 672 3349 (by decide +kernel)) (Block.ok.part holds26_28 0 1512 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_25 3768 253) (Block.add data26_26 (Block.part data26_27 0 672)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 3768 253 (by decide +kernel)) (Block.ok.add holds26_26 (Block.ok.part holds26_27 0 672 (by decide +kernel))))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_24 2973 1048) (Block.part data26_25 0 3768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 2973 1048 (by decide +kernel)) (Block.ok.part holds26_25 0 3768 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_23 2284 1737) (Block.part data26_24 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 2284 1737 (by decide +kernel)) (Block.ok.part holds26_24 0 2973 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_22 1796 2226) (Block.part data26_23 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 1796 2226 (by decide +kernel)) (Block.ok.part holds26_23 0 2284 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_21 1336 2685) (Block.part data26_22 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 1336 2685 (by decide +kernel)) (Block.ok.part holds26_22 0 1796 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_20 1086 2935) (Block.part data26_21 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 1086 2935 (by decide +kernel)) (Block.ok.part holds26_21 0 1336 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_19 632 3389) (Block.part data26_20 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 632 3389 (by decide +kernel)) (Block.ok.part holds26_20 0 1086 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_18 193 3828) (Block.part data26_19 0 632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 193 3828 (by decide +kernel)) (Block.ok.part holds26_19 0 632 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_16 3818 203) (Block.add data26_17 (Block.part data26_18 0 193)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 3818 203 (by decide +kernel)) (Block.ok.add holds26_17 (Block.ok.part holds26_18 0 193 (by decide +kernel))))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_15 3258 763) (Block.part data26_16 0 3818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 3258 763 (by decide +kernel)) (Block.ok.part holds26_16 0 3818 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_14 2506 1515) (Block.part data26_15 0 3258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2506 1515 (by decide +kernel)) (Block.ok.part holds26_15 0 3258 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_13 1941 2080) (Block.part data26_14 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 1941 2080 (by decide +kernel)) (Block.ok.part holds26_14 0 2506 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_12 1409 2612) (Block.part data26_13 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 1409 2612 (by decide +kernel)) (Block.ok.part holds26_13 0 1941 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_11 1236 2786) (Block.part data26_12 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 1236 2786 (by decide +kernel)) (Block.ok.part holds26_12 0 1409 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_10 1308 2713) (Block.part data26_11 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1308 2713 (by decide +kernel)) (Block.ok.part holds26_11 0 1236 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_9 1131 2890) (Block.part data26_10 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 1131 2890 (by decide +kernel)) (Block.ok.part holds26_10 0 1308 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_8 906 3115) (Block.part data26_9 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 906 3115 (by decide +kernel)) (Block.ok.part holds26_9 0 1131 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_7 557 3464) (Block.part data26_8 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 557 3464 (by decide +kernel)) (Block.ok.part holds26_8 0 906 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_6 188 3833) (Block.part data26_7 0 557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 188 3833 (by decide +kernel)) (Block.ok.part holds26_7 0 557 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_4 3992 29) (Block.add data26_5 (Block.part data26_6 0 188)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 3992 29 (by decide +kernel)) (Block.ok.add holds26_5 (Block.ok.part holds26_6 0 188 (by decide +kernel))))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_3 3844 177) (Block.part data26_4 0 3992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3844 177 (by decide +kernel)) (Block.ok.part holds26_4 0 3992 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 3726 295) (Block.part data26_3 0 3844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3726 295 (by decide +kernel)) (Block.ok.part holds26_3 0 3844 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 3722 299) (Block.part data26_2 0 3726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3722 299 (by decide +kernel)) (Block.ok.part holds26_2 0 3726 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 3847 174) (Block.part data26_1 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3847 174 (by decide +kernel)) (Block.ok.part holds26_1 0 3722 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 3847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 3847 (by decide +kernel))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_35 3317 697) data25_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 3317 697 (by decide +kernel)) holds25_36)

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_34 2923 1091) (Block.part data25_35 0 3317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 2923 1091 (by decide +kernel)) (Block.ok.part holds25_35 0 3317 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_33 2066 1948) (Block.part data25_34 0 2923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 2066 1948 (by decide +kernel)) (Block.ok.part holds25_34 0 2923 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_32 1365 2649) (Block.part data25_33 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 1365 2649 (by decide +kernel)) (Block.ok.part holds25_33 0 2066 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_31 775 3239) (Block.part data25_32 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 775 3239 (by decide +kernel)) (Block.ok.part holds25_32 0 1365 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_30 406 3608) (Block.part data25_31 0 775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 406 3608 (by decide +kernel)) (Block.ok.part holds25_31 0 775 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_28 3635 379) (Block.add data25_29 (Block.part data25_30 0 406)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 3635 379 (by decide +kernel)) (Block.ok.add holds25_29 (Block.ok.part holds25_30 0 406 (by decide +kernel))))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_27 2420 1594) (Block.part data25_28 0 3635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 2420 1594 (by decide +kernel)) (Block.ok.part holds25_28 0 3635 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_26 1252 2762) (Block.part data25_27 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 1252 2762 (by decide +kernel)) (Block.ok.part holds25_27 0 2420 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_24 3990 24) (Block.add data25_25 (Block.part data25_26 0 1252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 3990 24 (by decide +kernel)) (Block.ok.add holds25_25 (Block.ok.part holds25_26 0 1252 (by decide +kernel))))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_23 2662 1352) (Block.part data25_24 0 3990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 2662 1352 (by decide +kernel)) (Block.ok.part holds25_24 0 3990 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_22 1374 2640) (Block.part data25_23 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 1374 2640 (by decide +kernel)) (Block.ok.part holds25_23 0 2662 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_21 187 3827) (Block.part data25_22 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 187 3827 (by decide +kernel)) (Block.ok.part holds25_22 0 1374 (by decide +kernel)))
