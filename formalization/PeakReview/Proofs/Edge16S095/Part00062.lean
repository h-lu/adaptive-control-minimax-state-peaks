module

public import PeakReview.Proofs.Edge16S095.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,653 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_29 3334 654) (Block.part data19_30 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3334 654 (by decide +kernel)) (Block.ok.part holds19_30 0 3444 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_28 3114 875) (Block.part data19_29 0 3334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3114 875 (by decide +kernel)) (Block.ok.part holds19_29 0 3334 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_27 2885 1104) (Block.part data19_28 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2885 1104 (by decide +kernel)) (Block.ok.part holds19_28 0 3114 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_26 2705 1284) (Block.part data19_27 0 2885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2705 1284 (by decide +kernel)) (Block.ok.part holds19_27 0 2885 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_25 2394 1594) (Block.part data19_26 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2394 1594 (by decide +kernel)) (Block.ok.part holds19_26 0 2705 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_24 2163 1826) (Block.part data19_25 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2163 1826 (by decide +kernel)) (Block.ok.part holds19_25 0 2394 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_23 1696 2293) (Block.part data19_24 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1696 2293 (by decide +kernel)) (Block.ok.part holds19_24 0 2163 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_22 1291 2697) (Block.part data19_23 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1291 2697 (by decide +kernel)) (Block.ok.part holds19_23 0 1696 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_21 724 3265) (Block.part data19_22 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 724 3265 (by decide +kernel)) (Block.ok.part holds19_22 0 1291 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_20 383 3606) (Block.part data19_21 0 724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 383 3606 (by decide +kernel)) (Block.ok.part holds19_21 0 724 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 58 3931) (Block.part data19_20 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 58 3931 (by decide +kernel)) (Block.ok.part holds19_20 0 383 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 3801 188) (Block.add data19_18 (Block.part data19_19 0 58)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3801 188 (by decide +kernel)) (Block.ok.add holds19_18 (Block.ok.part holds19_19 0 58 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 3466 523) (Block.part data19_17 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3466 523 (by decide +kernel)) (Block.ok.part holds19_17 0 3801 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 3261 728) (Block.part data19_16 0 3466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3261 728 (by decide +kernel)) (Block.ok.part holds19_16 0 3466 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 3018 970) (Block.part data19_15 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3018 970 (by decide +kernel)) (Block.ok.part holds19_15 0 3261 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 2860 1129) (Block.part data19_14 0 3018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2860 1129 (by decide +kernel)) (Block.ok.part holds19_14 0 3018 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 2559 1430) (Block.part data19_13 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2559 1430 (by decide +kernel)) (Block.ok.part holds19_13 0 2860 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 2349 1639) (Block.part data19_12 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2349 1639 (by decide +kernel)) (Block.ok.part holds19_12 0 2559 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 2097 1892) (Block.part data19_11 0 2349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2097 1892 (by decide +kernel)) (Block.ok.part holds19_11 0 2349 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 1797 2192) (Block.part data19_10 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1797 2192 (by decide +kernel)) (Block.ok.part holds19_10 0 2097 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 1345 2644) (Block.part data19_9 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1345 2644 (by decide +kernel)) (Block.ok.part holds19_9 0 1797 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 841 3147) (Block.part data19_8 0 1345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 841 3147 (by decide +kernel)) (Block.ok.part holds19_8 0 1345 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 535 3454) (Block.part data19_7 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 535 3454 (by decide +kernel)) (Block.ok.part holds19_7 0 841 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 600 3389) (Block.part data19_6 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 600 3389 (by decide +kernel)) (Block.ok.part holds19_6 0 535 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 387 3602) (Block.part data19_5 0 600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 387 3602 (by decide +kernel)) (Block.ok.part holds19_5 0 600 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 118 3870) (Block.part data19_4 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 118 3870 (by decide +kernel)) (Block.ok.part holds19_4 0 387 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3899 90) (Block.add data19_2 (Block.part data19_3 0 118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3899 90 (by decide +kernel)) (Block.ok.add holds19_2 (Block.ok.part holds19_3 0 118 (by decide +kernel))))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3838 150) (Block.part data19_1 0 3899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3838 150 (by decide +kernel)) (Block.ok.part holds19_1 0 3899 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3838)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3838 (by decide +kernel))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_51 2733 1256) data18_52)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 2733 1256 (by decide +kernel)) holds18_52)

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_50 1570 2418) (Block.part data18_51 0 2733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 1570 2418 (by decide +kernel)) (Block.ok.part holds18_51 0 2733 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_49 518 3471) (Block.part data18_50 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 518 3471 (by decide +kernel)) (Block.ok.part holds18_50 0 1570 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_47 3248 740) (Block.add data18_48 (Block.part data18_49 0 518)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 3248 740 (by decide +kernel)) (Block.ok.add holds18_48 (Block.ok.part holds18_49 0 518 (by decide +kernel))))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_46 2063 1926) (Block.part data18_47 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 2063 1926 (by decide +kernel)) (Block.ok.part holds18_47 0 3248 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_45 841 3148) (Block.part data18_46 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 841 3148 (by decide +kernel)) (Block.ok.part holds18_46 0 2063 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_43 3649 340) (Block.add data18_44 (Block.part data18_45 0 841)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 3649 340 (by decide +kernel)) (Block.ok.add holds18_44 (Block.ok.part holds18_45 0 841 (by decide +kernel))))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_42 2631 1358) (Block.part data18_43 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 2631 1358 (by decide +kernel)) (Block.ok.part holds18_43 0 3649 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_41 1755 2233) (Block.part data18_42 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1755 2233 (by decide +kernel)) (Block.ok.part holds18_42 0 2631 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_40 817 3172) (Block.part data18_41 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 817 3172 (by decide +kernel)) (Block.ok.part holds18_41 0 1755 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_38 3813 175) (Block.add data18_39 (Block.part data18_40 0 817)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3813 175 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 817 (by decide +kernel))))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_37 2813 1176) (Block.part data18_38 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2813 1176 (by decide +kernel)) (Block.ok.part holds18_38 0 3813 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_36 1971 2018) (Block.part data18_37 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1971 2018 (by decide +kernel)) (Block.ok.part holds18_37 0 2813 (by decide +kernel)))
