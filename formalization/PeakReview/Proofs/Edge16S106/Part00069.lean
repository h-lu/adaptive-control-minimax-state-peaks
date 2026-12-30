module

public import PeakReview.Proofs.Edge16S106.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,799 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 2265 1756) (Block.part data21_19 0 2365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2265 1756 (by decide +kernel)) (Block.ok.part holds21_19 0 2365 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 1963 2058) (Block.part data21_18 0 2265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1963 2058 (by decide +kernel)) (Block.ok.part holds21_18 0 2265 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 1683 2338) (Block.part data21_17 0 1963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1683 2338 (by decide +kernel)) (Block.ok.part holds21_17 0 1963 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 1389 2633) (Block.part data21_16 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1389 2633 (by decide +kernel)) (Block.ok.part holds21_16 0 1683 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 1257 2764) (Block.part data21_15 0 1389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1257 2764 (by decide +kernel)) (Block.ok.part holds21_15 0 1389 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 1156 2865) (Block.part data21_14 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1156 2865 (by decide +kernel)) (Block.ok.part holds21_14 0 1257 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 1146 2875) (Block.part data21_13 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1146 2875 (by decide +kernel)) (Block.ok.part holds21_13 0 1156 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 1199 2822) (Block.part data21_12 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1199 2822 (by decide +kernel)) (Block.ok.part holds21_12 0 1146 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 1199 2823) (Block.part data21_11 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1199 2823 (by decide +kernel)) (Block.ok.part holds21_11 0 1199 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 1300 2721) (Block.part data21_10 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1300 2721 (by decide +kernel)) (Block.ok.part holds21_10 0 1199 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 1670 2351) (Block.part data21_9 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1670 2351 (by decide +kernel)) (Block.ok.part holds21_9 0 1300 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 1976 2045) (Block.part data21_8 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1976 2045 (by decide +kernel)) (Block.ok.part holds21_8 0 1670 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 2219 1802) (Block.part data21_7 0 1976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2219 1802 (by decide +kernel)) (Block.ok.part holds21_7 0 1976 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 2514 1508) (Block.part data21_6 0 2219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2514 1508 (by decide +kernel)) (Block.ok.part holds21_6 0 2219 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2694 1327) (Block.part data21_5 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2694 1327 (by decide +kernel)) (Block.ok.part holds21_5 0 2514 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2934 1087) (Block.part data21_4 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2934 1087 (by decide +kernel)) (Block.ok.part holds21_4 0 2694 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3267 754) (Block.part data21_3 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3267 754 (by decide +kernel)) (Block.ok.part holds21_3 0 2934 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3534 487) (Block.part data21_2 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3534 487 (by decide +kernel)) (Block.ok.part holds21_2 0 3267 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3769 252) (Block.part data21_1 0 3534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3769 252 (by decide +kernel)) (Block.ok.part holds21_1 0 3534 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3769)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3769 (by decide +kernel))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_58 3324 700) data20_59)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 3324 700 (by decide +kernel)) holds20_59)

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_57 2458 1566) (Block.part data20_58 0 3324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 2458 1566 (by decide +kernel)) (Block.ok.part holds20_58 0 3324 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_56 1575 2449) (Block.part data20_57 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 1575 2449 (by decide +kernel)) (Block.ok.part holds20_57 0 2458 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_55 681 3343) (Block.part data20_56 0 1575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 681 3343 (by decide +kernel)) (Block.ok.part holds20_56 0 1575 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_53 3799 225) (Block.add data20_54 (Block.part data20_55 0 681)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 3799 225 (by decide +kernel)) (Block.ok.add holds20_54 (Block.ok.part holds20_55 0 681 (by decide +kernel))))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_52 3141 883) (Block.part data20_53 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 3141 883 (by decide +kernel)) (Block.ok.part holds20_53 0 3799 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_51 2531 1492) (Block.part data20_52 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 2531 1492 (by decide +kernel)) (Block.ok.part holds20_52 0 3141 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_50 1818 2206) (Block.part data20_51 0 2531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1818 2206 (by decide +kernel)) (Block.ok.part holds20_51 0 2531 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_49 815 3209) (Block.part data20_50 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 815 3209 (by decide +kernel)) (Block.ok.part holds20_50 0 1818 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_47 4015 9) (Block.add data20_48 (Block.part data20_49 0 815)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 4015 9 (by decide +kernel)) (Block.ok.add holds20_48 (Block.ok.part holds20_49 0 815 (by decide +kernel))))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_46 3227 797) (Block.part data20_47 0 4015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 3227 797 (by decide +kernel)) (Block.ok.part holds20_47 0 4015 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_45 2326 1698) (Block.part data20_46 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 2326 1698 (by decide +kernel)) (Block.ok.part holds20_46 0 3227 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_44 1545 2479) (Block.part data20_45 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 1545 2479 (by decide +kernel)) (Block.ok.part holds20_45 0 2326 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_43 819 3205) (Block.part data20_44 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 819 3205 (by decide +kernel)) (Block.ok.part holds20_44 0 1545 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_41 4004 20) (Block.add data20_42 (Block.part data20_43 0 819)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 4004 20 (by decide +kernel)) (Block.ok.add holds20_42 (Block.ok.part holds20_43 0 819 (by decide +kernel))))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_40 3046 978) (Block.part data20_41 0 4004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 3046 978 (by decide +kernel)) (Block.ok.part holds20_41 0 4004 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_39 2283 1741) (Block.part data20_40 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2283 1741 (by decide +kernel)) (Block.ok.part holds20_40 0 3046 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_38 1401 2623) (Block.part data20_39 0 2283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1401 2623 (by decide +kernel)) (Block.ok.part holds20_39 0 2283 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_37 506 3518) (Block.part data20_38 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 506 3518 (by decide +kernel)) (Block.ok.part holds20_38 0 1401 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_35 3729 295) (Block.add data20_36 (Block.part data20_37 0 506)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3729 295 (by decide +kernel)) (Block.ok.add holds20_36 (Block.ok.part holds20_37 0 506 (by decide +kernel))))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_34 2848 1175) (Block.part data20_35 0 3729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 2848 1175 (by decide +kernel)) (Block.ok.part holds20_35 0 3729 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_33 1875 2149) (Block.part data20_34 0 2848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 1875 2149 (by decide +kernel)) (Block.ok.part holds20_34 0 2848 (by decide +kernel)))
