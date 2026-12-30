module

public import PeakReview.Proofs.Edge16S111.Part00069

/-! Terminal root 16. The kernel checks every transition on 163,642 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_30 731 3284) (Block.part data18_31 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 731 3284 (by decide +kernel)) (Block.ok.part holds18_31 0 1871 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_28 3597 419) (Block.add data18_29 (Block.part data18_30 0 731)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3597 419 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 731 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_27 2336 1679) (Block.part data18_28 0 3597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2336 1679 (by decide +kernel)) (Block.ok.part holds18_28 0 3597 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_26 963 3053) (Block.part data18_27 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 963 3053 (by decide +kernel)) (Block.ok.part holds18_27 0 2336 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_24 3748 268) (Block.add data18_25 (Block.part data18_26 0 963)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3748 268 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 963 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_23 2290 1725) (Block.part data18_24 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2290 1725 (by decide +kernel)) (Block.ok.part holds18_24 0 3748 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_22 1005 3010) (Block.part data18_23 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1005 3010 (by decide +kernel)) (Block.ok.part holds18_23 0 2290 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_20 3686 329) (Block.add data18_21 (Block.part data18_22 0 1005)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3686 329 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 1005 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_19 2209 1807) (Block.part data18_20 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2209 1807 (by decide +kernel)) (Block.ok.part holds18_20 0 3686 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_18 722 3293) (Block.part data18_19 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 722 3293 (by decide +kernel)) (Block.ok.part holds18_19 0 2209 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_16 3202 814) (Block.add data18_17 (Block.part data18_18 0 722)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3202 814 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 722 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_15 1674 2341) (Block.part data18_16 0 3202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1674 2341 (by decide +kernel)) (Block.ok.part holds18_16 0 3202 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_14 76 3940) (Block.part data18_15 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 76 3940 (by decide +kernel)) (Block.ok.part holds18_15 0 1674 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_12 2476 1540) (Block.add data18_13 (Block.part data18_14 0 76)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2476 1540 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 76 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_11 985 3030) (Block.part data18_12 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 985 3030 (by decide +kernel)) (Block.ok.part holds18_12 0 2476 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 3461 555) (Block.add data18_10 (Block.part data18_11 0 985)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3461 555 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 985 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_8 1818 2197) (Block.part data18_9 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1818 2197 (by decide +kernel)) (Block.ok.part holds18_9 0 3461 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_7 291 3725) (Block.part data18_8 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 291 3725 (by decide +kernel)) (Block.ok.part holds18_8 0 1818 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 2705 1310) (Block.add data18_6 (Block.part data18_7 0 291)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2705 1310 (by decide +kernel)) (Block.ok.add holds18_6 (Block.ok.part holds18_7 0 291 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 1058 2958) (Block.part data18_5 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1058 2958 (by decide +kernel)) (Block.ok.part holds18_5 0 2705 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 3335 681) (Block.add data18_3 (Block.part data18_4 0 1058)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3335 681 (by decide +kernel)) (Block.ok.add holds18_3 (Block.ok.part holds18_4 0 1058 (by decide +kernel))))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1704 2311) (Block.part data18_2 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1704 2311 (by decide +kernel)) (Block.ok.part holds18_2 0 3335 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1704 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_29 2897 1019) data17_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2897 1019 (by decide +kernel)) holds17_30)

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_28 1920 1995) (Block.part data17_29 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1920 1995 (by decide +kernel)) (Block.ok.part holds17_29 0 2897 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_27 788 3128) (Block.part data17_28 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 788 3128 (by decide +kernel)) (Block.ok.part holds17_28 0 1920 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_25 3520 396) (Block.add data17_26 (Block.part data17_27 0 788)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3520 396 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 788 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_24 2084 1831) (Block.part data17_25 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2084 1831 (by decide +kernel)) (Block.ok.part holds17_25 0 3520 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_23 610 3306) (Block.part data17_24 0 2084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 610 3306 (by decide +kernel)) (Block.ok.part holds17_24 0 2084 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_21 2954 962) (Block.add data17_22 (Block.part data17_23 0 610)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2954 962 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 610 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_20 1320 2595) (Block.part data17_21 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1320 2595 (by decide +kernel)) (Block.ok.part holds17_21 0 2954 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_18 3578 337) (Block.add data17_19 (Block.part data17_20 0 1320)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3578 337 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 1320 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_17 1965 1951) (Block.part data17_18 0 3578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1965 1951 (by decide +kernel)) (Block.ok.part holds17_18 0 3578 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_16 308 3607) (Block.part data17_17 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 308 3607 (by decide +kernel)) (Block.ok.part holds17_17 0 1965 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_14 2486 1429) (Block.add data17_15 (Block.part data17_16 0 308)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2486 1429 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 308 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_13 786 3130) (Block.part data17_14 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 786 3130 (by decide +kernel)) (Block.ok.part holds17_14 0 2486 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 2895 1021) (Block.add data17_12 (Block.part data17_13 0 786)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2895 1021 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 786 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_10 1065 2850) (Block.part data17_11 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1065 2850 (by decide +kernel)) (Block.ok.part holds17_11 0 2895 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 3083 832) (Block.add data17_9 (Block.part data17_10 0 1065)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3083 832 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 1065 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_7 1394 2522) (Block.part data17_8 0 3083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1394 2522 (by decide +kernel)) (Block.ok.part holds17_8 0 3083 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 3517 399) (Block.add data17_6 (Block.part data17_7 0 1394)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3517 399 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 1394 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 1707 2208) (Block.part data17_5 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1707 2208 (by decide +kernel)) (Block.ok.part holds17_5 0 3517 (by decide +kernel)))
