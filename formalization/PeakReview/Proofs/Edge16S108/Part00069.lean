module

public import PeakReview.Proofs.Edge16S108.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,116 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_10 861 3138) (Block.part data19_11 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 861 3138 (by decide +kernel)) (Block.ok.part holds19_11 0 1823 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 3849 150) (Block.add data19_9 (Block.part data19_10 0 861)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3849 150 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 861 (by decide +kernel))))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 2821 1178) (Block.part data19_8 0 3849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2821 1178 (by decide +kernel)) (Block.ok.part holds19_8 0 3849 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 1822 2177) (Block.part data19_7 0 2821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1822 2177 (by decide +kernel)) (Block.ok.part holds19_7 0 2821 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 852 3147) (Block.part data19_6 0 1822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 852 3147 (by decide +kernel)) (Block.ok.part holds19_6 0 1822 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 3644 355) (Block.add data19_4 (Block.part data19_5 0 852)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3644 355 (by decide +kernel)) (Block.ok.add holds19_4 (Block.ok.part holds19_5 0 852 (by decide +kernel))))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2462 1537) (Block.part data19_3 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2462 1537 (by decide +kernel)) (Block.ok.part holds19_3 0 3644 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1296 2703) (Block.part data19_2 0 2462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1296 2703 (by decide +kernel)) (Block.ok.part holds19_2 0 2462 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1296 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_43 3289 678) data18_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 3289 678 (by decide +kernel)) holds18_44)

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_42 2648 1319) (Block.part data18_43 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 2648 1319 (by decide +kernel)) (Block.ok.part holds18_43 0 3289 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_41 1976 1991) (Block.part data18_42 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1976 1991 (by decide +kernel)) (Block.ok.part holds18_42 0 2648 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_40 1239 2728) (Block.part data18_41 0 1976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1239 2728 (by decide +kernel)) (Block.ok.part holds18_41 0 1976 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_39 419 3548) (Block.part data18_40 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 419 3548 (by decide +kernel)) (Block.ok.part holds18_40 0 1239 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_37 3557 410) (Block.add data18_38 (Block.part data18_39 0 419)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 3557 410 (by decide +kernel)) (Block.ok.add holds18_38 (Block.ok.part holds18_39 0 419 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_36 2731 1236) (Block.part data18_37 0 3557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2731 1236 (by decide +kernel)) (Block.ok.part holds18_37 0 3557 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_35 1766 2201) (Block.part data18_36 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1766 2201 (by decide +kernel)) (Block.ok.part holds18_36 0 2731 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_34 551 3416) (Block.part data18_35 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 551 3416 (by decide +kernel)) (Block.ok.part holds18_35 0 1766 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_32 3451 516) (Block.add data18_33 (Block.part data18_34 0 551)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3451 516 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 551 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_31 2308 1659) (Block.part data18_32 0 3451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2308 1659 (by decide +kernel)) (Block.ok.part holds18_32 0 3451 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_30 1091 2876) (Block.part data18_31 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1091 2876 (by decide +kernel)) (Block.ok.part holds18_31 0 2308 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_28 3898 69) (Block.add data18_29 (Block.part data18_30 0 1091)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3898 69 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 1091 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_27 2705 1262) (Block.part data18_28 0 3898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2705 1262 (by decide +kernel)) (Block.ok.part holds18_28 0 3898 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_26 1333 2634) (Block.part data18_27 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1333 2634 (by decide +kernel)) (Block.ok.part holds18_27 0 2705 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_24 3959 8) (Block.add data18_25 (Block.part data18_26 0 1333)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3959 8 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 1333 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_23 2548 1419) (Block.part data18_24 0 3959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2548 1419 (by decide +kernel)) (Block.ok.part holds18_24 0 3959 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_22 983 2985) (Block.part data18_23 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 983 2985 (by decide +kernel)) (Block.ok.part holds18_23 0 2548 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_20 3365 602) (Block.add data18_21 (Block.part data18_22 0 983)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3365 602 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 983 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_19 1801 2166) (Block.part data18_20 0 3365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1801 2166 (by decide +kernel)) (Block.ok.part holds18_20 0 3365 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_18 210 3757) (Block.part data18_19 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 210 3757 (by decide +kernel)) (Block.ok.part holds18_19 0 1801 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_16 2598 1369) (Block.add data18_17 (Block.part data18_18 0 210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2598 1369 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 210 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_15 1031 2936) (Block.part data18_16 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1031 2936 (by decide +kernel)) (Block.ok.part holds18_16 0 2598 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_13 3463 504) (Block.add data18_14 (Block.part data18_15 0 1031)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3463 504 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 1031 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_12 1927 2040) (Block.part data18_13 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1927 2040 (by decide +kernel)) (Block.ok.part holds18_13 0 3463 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_11 374 3594) (Block.part data18_12 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 374 3594 (by decide +kernel)) (Block.ok.part holds18_12 0 1927 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 2929 1038) (Block.add data18_10 (Block.part data18_11 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2929 1038 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 374 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_8 1346 2621) (Block.part data18_9 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1346 2621 (by decide +kernel)) (Block.ok.part holds18_9 0 2929 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 3817 150) (Block.add data18_7 (Block.part data18_8 0 1346)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3817 150 (by decide +kernel)) (Block.ok.add holds18_7 (Block.ok.part holds18_8 0 1346 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 2239 1728) (Block.part data18_6 0 3817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2239 1728 (by decide +kernel)) (Block.ok.part holds18_6 0 3817 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 793 3174) (Block.part data18_5 0 2239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 793 3174 (by decide +kernel)) (Block.ok.part holds18_5 0 2239 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 3161 806) (Block.add data18_3 (Block.part data18_4 0 793)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3161 806 (by decide +kernel)) (Block.ok.add holds18_3 (Block.ok.part holds18_4 0 793 (by decide +kernel))))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1565 2402) (Block.part data18_2 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1565 2402 (by decide +kernel)) (Block.ok.part holds18_2 0 3161 (by decide +kernel)))
