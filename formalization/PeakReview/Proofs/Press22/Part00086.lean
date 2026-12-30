module

public import PeakReview.Proofs.Press22.Part00080

/-! Terminal root 22. The kernel checks every transition on 145,690 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds30_17 : Block.ok 22 data30_17 :=
  Block.pass (b := (Block.add (Block.part data31_16 3222 813) (Block.part data31_17 0 3175))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_16 3222 813 (by decide +kernel)) (Block.ok.part holds31_17 0 3175 (by decide +kernel)))

theorem holds30_16 : Block.ok 22 data30_16 :=
  Block.pass (b := (Block.add (Block.part data31_15 3337 698) (Block.part data31_16 0 3222))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_15 3337 698 (by decide +kernel)) (Block.ok.part holds31_16 0 3222 (by decide +kernel)))

theorem holds30_15 : Block.ok 22 data30_15 :=
  Block.pass (b := (Block.add (Block.part data31_14 3441 594) (Block.part data31_15 0 3337))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_14 3441 594 (by decide +kernel)) (Block.ok.part holds31_15 0 3337 (by decide +kernel)))

theorem holds30_14 : Block.ok 22 data30_14 :=
  Block.pass (b := (Block.add (Block.part data31_13 3583 452) (Block.part data31_14 0 3441))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_13 3583 452 (by decide +kernel)) (Block.ok.part holds31_14 0 3441 (by decide +kernel)))

theorem holds30_13 : Block.ok 22 data30_13 :=
  Block.pass (b := (Block.add (Block.part data31_12 3699 337) (Block.part data31_13 0 3583))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_12 3699 337 (by decide +kernel)) (Block.ok.part holds31_13 0 3583 (by decide +kernel)))

theorem holds30_12 : Block.ok 22 data30_12 :=
  Block.pass (b := (Block.add (Block.part data31_11 3718 317) (Block.part data31_12 0 3699))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_11 3718 317 (by decide +kernel)) (Block.ok.part holds31_12 0 3699 (by decide +kernel)))

theorem holds30_11 : Block.ok 22 data30_11 :=
  Block.pass (b := (Block.add (Block.part data31_10 3773 262) (Block.part data31_11 0 3718))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_10 3773 262 (by decide +kernel)) (Block.ok.part holds31_11 0 3718 (by decide +kernel)))

theorem holds30_10 : Block.ok 22 data30_10 :=
  Block.pass (b := (Block.add (Block.part data31_9 3807 228) (Block.part data31_10 0 3773))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_9 3807 228 (by decide +kernel)) (Block.ok.part holds31_10 0 3773 (by decide +kernel)))

theorem holds30_9 : Block.ok 22 data30_9 :=
  Block.pass (b := (Block.add (Block.part data31_8 3784 251) (Block.part data31_9 0 3807))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_8 3784 251 (by decide +kernel)) (Block.ok.part holds31_9 0 3807 (by decide +kernel)))

theorem holds30_8 : Block.ok 22 data30_8 :=
  Block.pass (b := (Block.add (Block.part data31_7 3707 328) (Block.part data31_8 0 3784))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_7 3707 328 (by decide +kernel)) (Block.ok.part holds31_8 0 3784 (by decide +kernel)))

theorem holds30_7 : Block.ok 22 data30_7 :=
  Block.pass (b := (Block.add (Block.part data31_6 3590 446) (Block.part data31_7 0 3707))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_6 3590 446 (by decide +kernel)) (Block.ok.part holds31_7 0 3707 (by decide +kernel)))

theorem holds30_6 : Block.ok 22 data30_6 :=
  Block.pass (b := (Block.add (Block.part data31_5 3576 459) (Block.part data31_6 0 3590))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_5 3576 459 (by decide +kernel)) (Block.ok.part holds31_6 0 3590 (by decide +kernel)))

theorem holds30_5 : Block.ok 22 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_4 3605 430) (Block.part data31_5 0 3576))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 3605 430 (by decide +kernel)) (Block.ok.part holds31_5 0 3576 (by decide +kernel)))

theorem holds30_4 : Block.ok 22 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_3 3667 368) (Block.part data31_4 0 3605))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 3667 368 (by decide +kernel)) (Block.ok.part holds31_4 0 3605 (by decide +kernel)))

theorem holds30_3 : Block.ok 22 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 3760 275) (Block.part data31_3 0 3667))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 3760 275 (by decide +kernel)) (Block.ok.part holds31_3 0 3667 (by decide +kernel)))

theorem holds30_2 : Block.ok 22 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 3828 207) (Block.part data31_2 0 3760))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 3828 207 (by decide +kernel)) (Block.ok.part holds31_2 0 3760 (by decide +kernel)))

theorem holds30_1 : Block.ok 22 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 3869 166) (Block.part data31_1 0 3828))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 3869 166 (by decide +kernel)) (Block.ok.part holds31_1 0 3828 (by decide +kernel)))

theorem holds30_0 : Block.ok 22 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 3869)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 3869 (by decide +kernel))

theorem holds29_69 : Block.ok 22 data29_69 :=
  Block.pass (b := (Block.part data30_66 1264 2778)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_66 1264 2778 (by decide +kernel))

theorem holds29_68 : Block.ok 22 data29_68 :=
  Block.pass (b := (Block.add (Block.part data30_65 2150 1891) (Block.part data30_66 0 1264))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_65 2150 1891 (by decide +kernel)) (Block.ok.part holds30_66 0 1264 (by decide +kernel)))

theorem holds29_67 : Block.ok 22 data29_67 :=
  Block.pass (b := (Block.add (Block.part data30_64 2941 1101) (Block.part data30_65 0 2150))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_64 2941 1101 (by decide +kernel)) (Block.ok.part holds30_65 0 2150 (by decide +kernel)))

theorem holds29_66 : Block.ok 22 data29_66 :=
  Block.pass (b := (Block.add (Block.part data30_63 3462 579) (Block.part data30_64 0 2941))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_63 3462 579 (by decide +kernel)) (Block.ok.part holds30_64 0 2941 (by decide +kernel)))

theorem holds29_65 : Block.ok 22 data29_65 :=
  Block.pass (b := (Block.add (Block.part data30_62 3712 329) (Block.part data30_63 0 3462))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_62 3712 329 (by decide +kernel)) (Block.ok.part holds30_63 0 3462 (by decide +kernel)))

theorem holds29_64 : Block.ok 22 data29_64 :=
  Block.pass (b := (Block.add (Block.part data30_61 3850 192) (Block.part data30_62 0 3712))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_61 3850 192 (by decide +kernel)) (Block.ok.part holds30_62 0 3712 (by decide +kernel)))

theorem holds29_63 : Block.ok 22 data29_63 :=
  Block.pass (b := (Block.add (Block.part data30_60 4037 4) (Block.part data30_61 0 3850))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_60 4037 4 (by decide +kernel)) (Block.ok.part holds30_61 0 3850 (by decide +kernel)))

theorem holds29_62 : Block.ok 22 data29_62 :=
  Block.pass (b := (Block.part data30_60 49 3988)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_60 49 3988 (by decide +kernel))

theorem holds29_61 : Block.ok 22 data29_61 :=
  Block.pass (b := (Block.add (Block.part data30_58 4011 31) (Block.add data30_59 (Block.part data30_60 0 49)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_58 4011 31 (by decide +kernel)) (Block.ok.add holds30_59 (Block.ok.part holds30_60 0 49 (by decide +kernel))))

theorem holds29_60 : Block.ok 22 data29_60 :=
  Block.pass (b := (Block.add (Block.part data30_57 4021 20) (Block.part data30_58 0 4011))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_57 4021 20 (by decide +kernel)) (Block.ok.part holds30_58 0 4011 (by decide +kernel)))

theorem holds29_59 : Block.ok 22 data29_59 :=
  Block.pass (b := (Block.part data30_57 58 3963)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_57 58 3963 (by decide +kernel))

theorem holds29_58 : Block.ok 22 data29_58 :=
  Block.pass (b := (Block.add (Block.part data30_56 195 3846) (Block.part data30_57 0 58))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_56 195 3846 (by decide +kernel)) (Block.ok.part holds30_57 0 58 (by decide +kernel)))

theorem holds29_57 : Block.ok 22 data29_57 :=
  Block.pass (b := (Block.add (Block.part data30_55 375 3667) (Block.part data30_56 0 195))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_55 375 3667 (by decide +kernel)) (Block.ok.part holds30_56 0 195 (by decide +kernel)))

theorem holds29_56 : Block.ok 22 data29_56 :=
  Block.pass (b := (Block.add (Block.part data30_54 618 3423) (Block.part data30_55 0 375))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_54 618 3423 (by decide +kernel)) (Block.ok.part holds30_55 0 375 (by decide +kernel)))

theorem holds29_55 : Block.ok 22 data29_55 :=
  Block.pass (b := (Block.add (Block.part data30_53 845 3197) (Block.part data30_54 0 618))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_53 845 3197 (by decide +kernel)) (Block.ok.part holds30_54 0 618 (by decide +kernel)))

theorem holds29_54 : Block.ok 22 data29_54 :=
  Block.pass (b := (Block.add (Block.part data30_52 1307 2734) (Block.part data30_53 0 845))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_52 1307 2734 (by decide +kernel)) (Block.ok.part holds30_53 0 845 (by decide +kernel)))

theorem holds29_53 : Block.ok 22 data29_53 :=
  Block.pass (b := (Block.add (Block.part data30_51 1908 2133) (Block.part data30_52 0 1307))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_51 1908 2133 (by decide +kernel)) (Block.ok.part holds30_52 0 1307 (by decide +kernel)))

theorem holds29_52 : Block.ok 22 data29_52 :=
  Block.pass (b := (Block.add (Block.part data30_50 2495 1547) (Block.part data30_51 0 1908))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_50 2495 1547 (by decide +kernel)) (Block.ok.part holds30_51 0 1908 (by decide +kernel)))
