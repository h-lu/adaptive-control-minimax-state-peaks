module

public import PeakReview.Proofs.Edge20S013.Part00027

/-! Terminal root 20. The kernel checks every transition on 167,349 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_11 1374 2649) (Block.part data19_12 0 1194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1374 2649 (by decide +kernel)) (Block.ok.part holds19_12 0 1194 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_10 1738 2285) (Block.part data19_11 0 1374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1738 2285 (by decide +kernel)) (Block.ok.part holds19_11 0 1374 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_9 2270 1752) (Block.part data19_10 0 1738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2270 1752 (by decide +kernel)) (Block.ok.part holds19_10 0 1738 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_8 2771 1252) (Block.part data19_9 0 2270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2771 1252 (by decide +kernel)) (Block.ok.part holds19_9 0 2270 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_7 3393 630) (Block.part data19_8 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3393 630 (by decide +kernel)) (Block.ok.part holds19_8 0 2771 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.part data19_7 203 3190)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_7 203 3190 (by decide +kernel))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_6 1145 2877) (Block.part data19_7 0 203))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1145 2877 (by decide +kernel)) (Block.ok.part holds19_7 0 203 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_5 2188 1835) (Block.part data19_6 0 1145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2188 1835 (by decide +kernel)) (Block.ok.part holds19_6 0 1145 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_4 3195 828) (Block.part data19_5 0 2188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3195 828 (by decide +kernel)) (Block.ok.part holds19_5 0 2188 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.part data19_4 332 2863)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_4 332 2863 (by decide +kernel))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 1509 2513) (Block.part data19_4 0 332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1509 2513 (by decide +kernel)) (Block.ok.part holds19_4 0 332 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 2745 1278) (Block.part data19_3 0 1509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2745 1278 (by decide +kernel)) (Block.ok.part holds19_3 0 1509 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.part data19_2 50 2695)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 50 2695 (by decide +kernel))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1372 2651) (Block.part data19_2 0 50))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1372 2651 (by decide +kernel)) (Block.ok.part holds19_2 0 50 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2714 1308) (Block.part data19_1 0 1372))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2714 1308 (by decide +kernel)) (Block.ok.part holds19_1 0 1372 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2714)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2714 (by decide +kernel))

theorem holds17_57 : Block.ok 20 data17_57 :=
  Block.pass (b := (Block.part data18_55 160 3801)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_55 160 3801 (by decide +kernel))

theorem holds17_56 : Block.ok 20 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_54 515 3446) (Block.part data18_55 0 160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 515 3446 (by decide +kernel)) (Block.ok.part holds18_55 0 160 (by decide +kernel)))

theorem holds17_55 : Block.ok 20 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_53 834 3127) (Block.part data18_54 0 515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 834 3127 (by decide +kernel)) (Block.ok.part holds18_54 0 515 (by decide +kernel)))

theorem holds17_54 : Block.ok 20 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_52 1212 2749) (Block.part data18_53 0 834))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 1212 2749 (by decide +kernel)) (Block.ok.part holds18_53 0 834 (by decide +kernel)))

theorem holds17_53 : Block.ok 20 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_51 1718 2243) (Block.part data18_52 0 1212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 1718 2243 (by decide +kernel)) (Block.ok.part holds18_52 0 1212 (by decide +kernel)))

theorem holds17_52 : Block.ok 20 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_50 2133 1828) (Block.part data18_51 0 1718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2133 1828 (by decide +kernel)) (Block.ok.part holds18_51 0 1718 (by decide +kernel)))

theorem holds17_51 : Block.ok 20 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_49 2530 1431) (Block.part data18_50 0 2133))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 2530 1431 (by decide +kernel)) (Block.ok.part holds18_50 0 2133 (by decide +kernel)))

theorem holds17_50 : Block.ok 20 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_48 2959 1002) (Block.part data18_49 0 2530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 2959 1002 (by decide +kernel)) (Block.ok.part holds18_49 0 2530 (by decide +kernel)))

theorem holds17_49 : Block.ok 20 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_47 3263 698) (Block.part data18_48 0 2959))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 3263 698 (by decide +kernel)) (Block.ok.part holds18_48 0 2959 (by decide +kernel)))

theorem holds17_48 : Block.ok 20 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_46 3502 459) (Block.part data18_47 0 3263))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3502 459 (by decide +kernel)) (Block.ok.part holds18_47 0 3263 (by decide +kernel)))

theorem holds17_47 : Block.ok 20 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_45 3665 296) (Block.part data18_46 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 3665 296 (by decide +kernel)) (Block.ok.part holds18_46 0 3502 (by decide +kernel)))

theorem holds17_46 : Block.ok 20 data17_46 :=
  Block.pass (b := (Block.part data18_45 4 3661)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_45 4 3661 (by decide +kernel))

theorem holds17_45 : Block.ok 20 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_44 248 3713) (Block.part data18_45 0 4))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 248 3713 (by decide +kernel)) (Block.ok.part holds18_45 0 4 (by decide +kernel)))

theorem holds17_44 : Block.ok 20 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_43 593 3368) (Block.part data18_44 0 248))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 593 3368 (by decide +kernel)) (Block.ok.part holds18_44 0 248 (by decide +kernel)))

theorem holds17_43 : Block.ok 20 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_42 750 3211) (Block.part data18_43 0 593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 750 3211 (by decide +kernel)) (Block.ok.part holds18_43 0 593 (by decide +kernel)))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_41 877 3084) (Block.part data18_42 0 750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 877 3084 (by decide +kernel)) (Block.ok.part holds18_42 0 750 (by decide +kernel)))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_40 933 3028) (Block.part data18_41 0 877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 933 3028 (by decide +kernel)) (Block.ok.part holds18_41 0 877 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_39 926 3035) (Block.part data18_40 0 933))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 926 3035 (by decide +kernel)) (Block.ok.part holds18_40 0 933 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_38 860 3101) (Block.part data18_39 0 926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 860 3101 (by decide +kernel)) (Block.ok.part holds18_39 0 926 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_37 724 3236) (Block.part data18_38 0 860))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 724 3236 (by decide +kernel)) (Block.ok.part holds18_38 0 860 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_36 633 3328) (Block.part data18_37 0 724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 633 3328 (by decide +kernel)) (Block.ok.part holds18_37 0 724 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_35 527 3434) (Block.part data18_36 0 633))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 527 3434 (by decide +kernel)) (Block.ok.part holds18_36 0 633 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_34 444 3517) (Block.part data18_35 0 527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 444 3517 (by decide +kernel)) (Block.ok.part holds18_35 0 527 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_33 373 3588) (Block.part data18_34 0 444))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 373 3588 (by decide +kernel)) (Block.ok.part holds18_34 0 444 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_32 256 3705) (Block.part data18_33 0 373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 256 3705 (by decide +kernel)) (Block.ok.part holds18_33 0 373 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_31 208 3753) (Block.part data18_32 0 256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 208 3753 (by decide +kernel)) (Block.ok.part holds18_32 0 256 (by decide +kernel)))
