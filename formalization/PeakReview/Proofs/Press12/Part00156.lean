module

public import PeakReview.Proofs.Press12.Part00150

/-! Terminal root 12. The kernel checks every transition on 146,970 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_60 : Block.ok 12 data34_60 :=
  Block.pass (b := (Block.add (Block.part data35_68 639 3436) (Block.part data35_69 0 1306))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_68 639 3436 (by decide +kernel)) (Block.ok.part holds35_69 0 1306 (by decide +kernel)))

theorem holds34_59 : Block.ok 12 data34_59 :=
  Block.pass (b := (Block.add (Block.part data35_66 3925 151) (Block.add data35_67 (Block.part data35_68 0 639)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_66 3925 151 (by decide +kernel)) (Block.ok.add holds35_67 (Block.ok.part holds35_68 0 639 (by decide +kernel))))

theorem holds34_58 : Block.ok 12 data34_58 :=
  Block.pass (b := (Block.add (Block.part data35_65 3225 850) (Block.part data35_66 0 3925))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_65 3225 850 (by decide +kernel)) (Block.ok.part holds35_66 0 3925 (by decide +kernel)))

theorem holds34_57 : Block.ok 12 data34_57 :=
  Block.pass (b := (Block.add (Block.part data35_64 2632 1444) (Block.part data35_65 0 3225))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_64 2632 1444 (by decide +kernel)) (Block.ok.part holds35_65 0 3225 (by decide +kernel)))

theorem holds34_56 : Block.ok 12 data34_56 :=
  Block.pass (b := (Block.add (Block.part data35_63 2246 1830) (Block.part data35_64 0 2632))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_63 2246 1830 (by decide +kernel)) (Block.ok.part holds35_64 0 2632 (by decide +kernel)))

theorem holds34_55 : Block.ok 12 data34_55 :=
  Block.pass (b := (Block.add (Block.part data35_62 2067 2008) (Block.part data35_63 0 2246))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_62 2067 2008 (by decide +kernel)) (Block.ok.part holds35_63 0 2246 (by decide +kernel)))

theorem holds34_54 : Block.ok 12 data34_54 :=
  Block.pass (b := (Block.add (Block.part data35_61 1753 2323) (Block.part data35_62 0 2067))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_61 1753 2323 (by decide +kernel)) (Block.ok.part holds35_62 0 2067 (by decide +kernel)))

theorem holds34_53 : Block.ok 12 data34_53 :=
  Block.pass (b := (Block.add (Block.part data35_60 1534 2542) (Block.part data35_61 0 1753))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_60 1534 2542 (by decide +kernel)) (Block.ok.part holds35_61 0 1753 (by decide +kernel)))

theorem holds34_52 : Block.ok 12 data34_52 :=
  Block.pass (b := (Block.add (Block.part data35_59 1149 2927) (Block.part data35_60 0 1534))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_59 1149 2927 (by decide +kernel)) (Block.ok.part holds35_60 0 1534 (by decide +kernel)))

theorem holds34_51 : Block.ok 12 data34_51 :=
  Block.pass (b := (Block.add (Block.part data35_58 766 3309) (Block.part data35_59 0 1149))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_58 766 3309 (by decide +kernel)) (Block.ok.part holds35_59 0 1149 (by decide +kernel)))

theorem holds34_50 : Block.ok 12 data34_50 :=
  Block.pass (b := (Block.add (Block.part data35_57 185 3891) (Block.part data35_58 0 766))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_57 185 3891 (by decide +kernel)) (Block.ok.part holds35_58 0 766 (by decide +kernel)))

theorem holds34_49 : Block.ok 12 data34_49 :=
  Block.pass (b := (Block.add (Block.part data35_55 3643 432) (Block.add data35_56 (Block.part data35_57 0 185)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_55 3643 432 (by decide +kernel)) (Block.ok.add holds35_56 (Block.ok.part holds35_57 0 185 (by decide +kernel))))

theorem holds34_48 : Block.ok 12 data34_48 :=
  Block.pass (b := (Block.add (Block.part data35_54 3000 1076) (Block.part data35_55 0 3643))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_54 3000 1076 (by decide +kernel)) (Block.ok.part holds35_55 0 3643 (by decide +kernel)))

theorem holds34_47 : Block.ok 12 data34_47 :=
  Block.pass (b := (Block.add (Block.part data35_53 2362 1714) (Block.part data35_54 0 3000))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_53 2362 1714 (by decide +kernel)) (Block.ok.part holds35_54 0 3000 (by decide +kernel)))

theorem holds34_46 : Block.ok 12 data34_46 :=
  Block.pass (b := (Block.add (Block.part data35_52 1749 2326) (Block.part data35_53 0 2362))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_52 1749 2326 (by decide +kernel)) (Block.ok.part holds35_53 0 2362 (by decide +kernel)))

theorem holds34_45 : Block.ok 12 data34_45 :=
  Block.pass (b := (Block.add (Block.part data35_51 1207 2869) (Block.part data35_52 0 1749))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_51 1207 2869 (by decide +kernel)) (Block.ok.part holds35_52 0 1749 (by decide +kernel)))

theorem holds34_44 : Block.ok 12 data34_44 :=
  Block.pass (b := (Block.add (Block.part data35_50 802 3274) (Block.part data35_51 0 1207))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_50 802 3274 (by decide +kernel)) (Block.ok.part holds35_51 0 1207 (by decide +kernel)))

theorem holds34_43 : Block.ok 12 data34_43 :=
  Block.pass (b := (Block.add (Block.part data35_49 468 3607) (Block.part data35_50 0 802))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_49 468 3607 (by decide +kernel)) (Block.ok.part holds35_50 0 802 (by decide +kernel)))

theorem holds34_42 : Block.ok 12 data34_42 :=
  Block.pass (b := (Block.add (Block.part data35_48 188 3888) (Block.part data35_49 0 468))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_48 188 3888 (by decide +kernel)) (Block.ok.part holds35_49 0 468 (by decide +kernel)))

theorem holds34_41 : Block.ok 12 data34_41 :=
  Block.pass (b := (Block.add (Block.part data35_46 3920 155) (Block.add data35_47 (Block.part data35_48 0 188)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_46 3920 155 (by decide +kernel)) (Block.ok.add holds35_47 (Block.ok.part holds35_48 0 188 (by decide +kernel))))

theorem holds34_40 : Block.ok 12 data34_40 :=
  Block.pass (b := (Block.add (Block.part data35_45 3525 551) (Block.part data35_46 0 3920))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_45 3525 551 (by decide +kernel)) (Block.ok.part holds35_46 0 3920 (by decide +kernel)))

theorem holds34_39 : Block.ok 12 data34_39 :=
  Block.pass (b := (Block.add (Block.part data35_44 2996 1080) (Block.part data35_45 0 3525))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_44 2996 1080 (by decide +kernel)) (Block.ok.part holds35_45 0 3525 (by decide +kernel)))

theorem holds34_38 : Block.ok 12 data34_38 :=
  Block.pass (b := (Block.add (Block.part data35_43 2549 1526) (Block.part data35_44 0 2996))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_43 2549 1526 (by decide +kernel)) (Block.ok.part holds35_44 0 2996 (by decide +kernel)))

theorem holds34_37 : Block.ok 12 data34_37 :=
  Block.pass (b := (Block.add (Block.part data35_42 2125 1951) (Block.part data35_43 0 2549))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_42 2125 1951 (by decide +kernel)) (Block.ok.part holds35_43 0 2549 (by decide +kernel)))

theorem holds34_36 : Block.ok 12 data34_36 :=
  Block.pass (b := (Block.add (Block.part data35_41 1692 2384) (Block.part data35_42 0 2125))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_41 1692 2384 (by decide +kernel)) (Block.ok.part holds35_42 0 2125 (by decide +kernel)))

theorem holds34_35 : Block.ok 12 data34_35 :=
  Block.pass (b := (Block.add (Block.part data35_40 1271 2804) (Block.part data35_41 0 1692))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_40 1271 2804 (by decide +kernel)) (Block.ok.part holds35_41 0 1692 (by decide +kernel)))

theorem holds34_34 : Block.ok 12 data34_34 :=
  Block.pass (b := (Block.add (Block.part data35_39 669 3407) (Block.part data35_40 0 1271))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_39 669 3407 (by decide +kernel)) (Block.ok.part holds35_40 0 1271 (by decide +kernel)))

theorem holds34_33 : Block.ok 12 data34_33 :=
  Block.pass (b := (Block.add (Block.part data35_38 221 3855) (Block.part data35_39 0 669))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_38 221 3855 (by decide +kernel)) (Block.ok.part holds35_39 0 669 (by decide +kernel)))

theorem holds34_32 : Block.ok 12 data34_32 :=
  Block.pass (b := (Block.add (Block.part data35_36 3800 276) (Block.add data35_37 (Block.part data35_38 0 221)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_36 3800 276 (by decide +kernel)) (Block.ok.add holds35_37 (Block.ok.part holds35_38 0 221 (by decide +kernel))))

theorem holds34_31 : Block.ok 12 data34_31 :=
  Block.pass (b := (Block.add (Block.part data35_35 3288 788) (Block.part data35_36 0 3800))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_35 3288 788 (by decide +kernel)) (Block.ok.part holds35_36 0 3800 (by decide +kernel)))

theorem holds34_30 : Block.ok 12 data34_30 :=
  Block.pass (b := (Block.add (Block.part data35_34 2733 1342) (Block.part data35_35 0 3288))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_34 2733 1342 (by decide +kernel)) (Block.ok.part holds35_35 0 3288 (by decide +kernel)))

theorem holds34_29 : Block.ok 12 data34_29 :=
  Block.pass (b := (Block.add (Block.part data35_33 2151 1925) (Block.part data35_34 0 2733))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_33 2151 1925 (by decide +kernel)) (Block.ok.part holds35_34 0 2733 (by decide +kernel)))

theorem holds34_28 : Block.ok 12 data34_28 :=
  Block.pass (b := (Block.add (Block.part data35_32 1502 2574) (Block.part data35_33 0 2151))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_32 1502 2574 (by decide +kernel)) (Block.ok.part holds35_33 0 2151 (by decide +kernel)))

theorem holds34_27 : Block.ok 12 data34_27 :=
  Block.pass (b := (Block.add (Block.part data35_31 951 3124) (Block.part data35_32 0 1502))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_31 951 3124 (by decide +kernel)) (Block.ok.part holds35_32 0 1502 (by decide +kernel)))

theorem holds34_26 : Block.ok 12 data34_26 :=
  Block.pass (b := (Block.add (Block.part data35_30 439 3637) (Block.part data35_31 0 951))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_30 439 3637 (by decide +kernel)) (Block.ok.part holds35_31 0 951 (by decide +kernel)))

theorem holds34_25 : Block.ok 12 data34_25 :=
  Block.pass (b := (Block.add (Block.part data35_28 3934 142) (Block.add data35_29 (Block.part data35_30 0 439)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_28 3934 142 (by decide +kernel)) (Block.ok.add holds35_29 (Block.ok.part holds35_30 0 439 (by decide +kernel))))
