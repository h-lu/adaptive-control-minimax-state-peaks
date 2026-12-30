module

public import PeakReview.Proofs.Edge16S102.Part00055

/-! Terminal root 16. The kernel checks every transition on 169,100 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 815 3150) (Block.part data21_4 0 827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 815 3150 (by decide +kernel)) (Block.ok.part holds21_4 0 827 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 700 3264) (Block.part data21_3 0 815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 700 3264 (by decide +kernel)) (Block.ok.part holds21_3 0 815 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 382 3583) (Block.part data21_2 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 382 3583 (by decide +kernel)) (Block.ok.part holds21_2 0 700 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 382 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.part data20_48 11 3978)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_48 11 3978 (by decide +kernel))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_46 3769 219) (Block.add data20_47 (Block.part data20_48 0 11)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3769 219 (by decide +kernel)) (Block.ok.add holds20_47 (Block.ok.part holds20_48 0 11 (by decide +kernel))))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_45 3492 497) (Block.part data20_46 0 3769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3492 497 (by decide +kernel)) (Block.ok.part holds20_46 0 3769 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_44 3114 874) (Block.part data20_45 0 3492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3114 874 (by decide +kernel)) (Block.ok.part holds20_45 0 3492 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 2638 1351) (Block.part data20_44 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2638 1351 (by decide +kernel)) (Block.ok.part holds20_44 0 3114 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_42 2230 1758) (Block.part data20_43 0 2638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2230 1758 (by decide +kernel)) (Block.ok.part holds20_43 0 2638 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_41 1817 2172) (Block.part data20_42 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 1817 2172 (by decide +kernel)) (Block.ok.part holds20_42 0 2230 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_40 1287 2701) (Block.part data20_41 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 1287 2701 (by decide +kernel)) (Block.ok.part holds20_41 0 1817 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 727 3262) (Block.part data20_40 0 1287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 727 3262 (by decide +kernel)) (Block.ok.part holds20_40 0 1287 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 237 3751) (Block.part data20_39 0 727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 237 3751 (by decide +kernel)) (Block.ok.part holds20_39 0 727 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_36 3750 238) (Block.add data20_37 (Block.part data20_38 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3750 238 (by decide +kernel)) (Block.ok.add holds20_37 (Block.ok.part holds20_38 0 237 (by decide +kernel))))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_35 3175 814) (Block.part data20_36 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3175 814 (by decide +kernel)) (Block.ok.part holds20_36 0 3750 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_34 2771 1217) (Block.part data20_35 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2771 1217 (by decide +kernel)) (Block.ok.part holds20_35 0 3175 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_33 2308 1681) (Block.part data20_34 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2308 1681 (by decide +kernel)) (Block.ok.part holds20_34 0 2771 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 1900 2089) (Block.part data20_33 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1900 2089 (by decide +kernel)) (Block.ok.part holds20_33 0 2308 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 1557 2431) (Block.part data20_32 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1557 2431 (by decide +kernel)) (Block.ok.part holds20_32 0 1900 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 1016 2973) (Block.part data20_31 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 1016 2973 (by decide +kernel)) (Block.ok.part holds20_31 0 1557 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 368 3620) (Block.part data20_30 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 368 3620 (by decide +kernel)) (Block.ok.part holds20_30 0 1016 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_27 3898 90) (Block.add data20_28 (Block.part data20_29 0 368)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3898 90 (by decide +kernel)) (Block.ok.add holds20_28 (Block.ok.part holds20_29 0 368 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 3332 657) (Block.part data20_27 0 3898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3332 657 (by decide +kernel)) (Block.ok.part holds20_27 0 3898 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_25 2838 1150) (Block.part data20_26 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2838 1150 (by decide +kernel)) (Block.ok.part holds20_26 0 3332 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_24 2341 1648) (Block.part data20_25 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2341 1648 (by decide +kernel)) (Block.ok.part holds20_25 0 2838 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_23 2009 1979) (Block.part data20_24 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2009 1979 (by decide +kernel)) (Block.ok.part holds20_24 0 2341 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_22 1664 2325) (Block.part data20_23 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1664 2325 (by decide +kernel)) (Block.ok.part holds20_23 0 2009 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_21 1199 2789) (Block.part data20_22 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1199 2789 (by decide +kernel)) (Block.ok.part holds20_22 0 1664 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 758 3231) (Block.part data20_21 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 758 3231 (by decide +kernel)) (Block.ok.part holds20_21 0 1199 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 454 3534) (Block.part data20_20 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 454 3534 (by decide +kernel)) (Block.ok.part holds20_20 0 758 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 153 3836) (Block.part data20_19 0 454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 153 3836 (by decide +kernel)) (Block.ok.part holds20_19 0 454 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 3867 122) (Block.add data20_17 (Block.part data20_18 0 153)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3867 122 (by decide +kernel)) (Block.ok.add holds20_17 (Block.ok.part holds20_18 0 153 (by decide +kernel))))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 3645 344) (Block.part data20_16 0 3867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3645 344 (by decide +kernel)) (Block.ok.part holds20_16 0 3867 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 3516 472) (Block.part data20_15 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3516 472 (by decide +kernel)) (Block.ok.part holds20_15 0 3645 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 3419 570) (Block.part data20_14 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3419 570 (by decide +kernel)) (Block.ok.part holds20_14 0 3516 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 3271 717) (Block.part data20_13 0 3419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3271 717 (by decide +kernel)) (Block.ok.part holds20_13 0 3419 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 3108 881) (Block.part data20_12 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3108 881 (by decide +kernel)) (Block.ok.part holds20_12 0 3271 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 2921 1067) (Block.part data20_11 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2921 1067 (by decide +kernel)) (Block.ok.part holds20_11 0 3108 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 2760 1229) (Block.part data20_10 0 2921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2760 1229 (by decide +kernel)) (Block.ok.part holds20_10 0 2921 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 2436 1552) (Block.part data20_9 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2436 1552 (by decide +kernel)) (Block.ok.part holds20_9 0 2760 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 2152 1837) (Block.part data20_8 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2152 1837 (by decide +kernel)) (Block.ok.part holds20_8 0 2436 (by decide +kernel)))
