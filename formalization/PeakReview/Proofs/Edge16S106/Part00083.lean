module

public import PeakReview.Proofs.Edge16S106.Part00076

/-! Terminal root 16. The kernel checks every transition on 166,218 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_32 1367 2602) (Block.part data19_33 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1367 2602 (by decide +kernel)) (Block.ok.part holds19_33 0 2714 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_31 32 3938) (Block.part data19_32 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 32 3938 (by decide +kernel)) (Block.ok.part holds19_32 0 1367 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_29 2577 1392) (Block.add data19_30 (Block.part data19_31 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2577 1392 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 32 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_28 1298 2671) (Block.part data19_29 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1298 2671 (by decide +kernel)) (Block.ok.part holds19_29 0 2577 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_27 131 3838) (Block.part data19_28 0 1298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 131 3838 (by decide +kernel)) (Block.ok.part holds19_28 0 1298 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_25 2699 1271) (Block.add data19_26 (Block.part data19_27 0 131)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2699 1271 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 131 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_24 1294 2675) (Block.part data19_25 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1294 2675 (by decide +kernel)) (Block.ok.part holds19_25 0 2699 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_23 156 3813) (Block.part data19_24 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 156 3813 (by decide +kernel)) (Block.ok.part holds19_24 0 1294 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_21 2933 1036) (Block.add data19_22 (Block.part data19_23 0 156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2933 1036 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 156 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_20 1691 2278) (Block.part data19_21 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1691 2278 (by decide +kernel)) (Block.ok.part holds19_21 0 2933 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_19 417 3553) (Block.part data19_20 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 417 3553 (by decide +kernel)) (Block.ok.part holds19_20 0 1691 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 3337 632) (Block.add data19_18 (Block.part data19_19 0 417)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3337 632 (by decide +kernel)) (Block.ok.add holds19_18 (Block.ok.part holds19_19 0 417 (by decide +kernel))))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_16 2230 1739) (Block.part data19_17 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2230 1739 (by decide +kernel)) (Block.ok.part holds19_17 0 3337 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 1121 2848) (Block.part data19_16 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1121 2848 (by decide +kernel)) (Block.ok.part holds19_16 0 2230 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 3904 65) (Block.add data19_14 (Block.part data19_15 0 1121)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3904 65 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 1121 (by decide +kernel))))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 2843 1127) (Block.part data19_13 0 3904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2843 1127 (by decide +kernel)) (Block.ok.part holds19_13 0 3904 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 1900 2069) (Block.part data19_12 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1900 2069 (by decide +kernel)) (Block.ok.part holds19_12 0 2843 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_10 912 3057) (Block.part data19_11 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 912 3057 (by decide +kernel)) (Block.ok.part holds19_11 0 1900 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 3685 284) (Block.add data19_9 (Block.part data19_10 0 912)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3685 284 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 912 (by decide +kernel))))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 2577 1392) (Block.part data19_8 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2577 1392 (by decide +kernel)) (Block.ok.part holds19_8 0 3685 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 1595 2375) (Block.part data19_7 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1595 2375 (by decide +kernel)) (Block.ok.part holds19_7 0 2577 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 497 3472) (Block.part data19_6 0 1595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 497 3472 (by decide +kernel)) (Block.ok.part holds19_6 0 1595 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 3503 466) (Block.add data19_4 (Block.part data19_5 0 497)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3503 466 (by decide +kernel)) (Block.ok.add holds19_4 (Block.ok.part holds19_5 0 497 (by decide +kernel))))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2353 1616) (Block.part data19_3 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2353 1616 (by decide +kernel)) (Block.ok.part holds19_3 0 3503 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1152 2817) (Block.part data19_2 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1152 2817 (by decide +kernel)) (Block.ok.part holds19_2 0 2353 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1152 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 2788 1195) data18_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2788 1195 (by decide +kernel)) holds18_38)

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 1564 2419) (Block.part data18_37 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1564 2419 (by decide +kernel)) (Block.ok.part holds18_37 0 2788 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_35 313 3670) (Block.part data18_36 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 313 3670 (by decide +kernel)) (Block.ok.part holds18_36 0 1564 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 2763 1220) (Block.add data18_34 (Block.part data18_35 0 313)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2763 1220 (by decide +kernel)) (Block.ok.add holds18_34 (Block.ok.part holds18_35 0 313 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_32 1401 2582) (Block.part data18_33 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1401 2582 (by decide +kernel)) (Block.ok.part holds18_33 0 2763 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 3878 105) (Block.add data18_31 (Block.part data18_32 0 1401)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 3878 105 (by decide +kernel)) (Block.ok.add holds18_31 (Block.ok.part holds18_32 0 1401 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 2594 1388) (Block.part data18_30 0 3878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2594 1388 (by decide +kernel)) (Block.ok.part holds18_30 0 3878 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 1132 2851) (Block.part data18_29 0 2594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1132 2851 (by decide +kernel)) (Block.ok.part holds18_29 0 2594 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 3755 228) (Block.add data18_27 (Block.part data18_28 0 1132)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3755 228 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 1132 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 2585 1398) (Block.part data18_26 0 3755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2585 1398 (by decide +kernel)) (Block.ok.part holds18_26 0 3755 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 1181 2802) (Block.part data18_25 0 2585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1181 2802 (by decide +kernel)) (Block.ok.part holds18_25 0 2585 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 45 3938) (Block.part data18_24 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 45 3938 (by decide +kernel)) (Block.ok.part holds18_24 0 1181 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 2792 1191) (Block.add data18_22 (Block.part data18_23 0 45)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2792 1191 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 45 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 1584 2399) (Block.part data18_21 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1584 2399 (by decide +kernel)) (Block.ok.part holds18_21 0 2792 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 173 3809) (Block.part data18_20 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 173 3809 (by decide +kernel)) (Block.ok.part holds18_20 0 1584 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2958 1025) (Block.add data18_18 (Block.part data18_19 0 173)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2958 1025 (by decide +kernel)) (Block.ok.add holds18_18 (Block.ok.part holds18_19 0 173 (by decide +kernel))))
