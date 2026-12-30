module

public import PeakReview.Proofs.Edge16S017.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,294 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_5 203 3526)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 203 3526 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 597 3211) (Block.part data19_5 0 203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 597 3211 (by decide +kernel)) (Block.ok.part holds19_5 0 203 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 1251 2558) (Block.part data19_4 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1251 2558 (by decide +kernel)) (Block.ok.part holds19_4 0 597 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1888 1920) (Block.part data19_3 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1888 1920 (by decide +kernel)) (Block.ok.part holds19_3 0 1251 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2574 1235) (Block.part data19_2 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2574 1235 (by decide +kernel)) (Block.ok.part holds19_2 0 1888 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3177 631) (Block.part data19_1 0 2574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3177 631 (by decide +kernel)) (Block.ok.part holds19_1 0 2574 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3177 (by decide +kernel))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 3610 284) data18_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3610 284 (by decide +kernel)) holds18_12)

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 3359 535) (Block.part data18_11 0 3610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3359 535 (by decide +kernel)) (Block.ok.part holds18_11 0 3610 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 3082 812) (Block.part data18_10 0 3359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3082 812 (by decide +kernel)) (Block.ok.part holds18_10 0 3359 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 2977 917) (Block.part data18_9 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2977 917 (by decide +kernel)) (Block.ok.part holds18_9 0 3082 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 2804 1090) (Block.part data18_8 0 2977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2804 1090 (by decide +kernel)) (Block.ok.part holds18_8 0 2977 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 2786 1107) (Block.part data18_7 0 2804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2786 1107 (by decide +kernel)) (Block.ok.part holds18_7 0 2804 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 2926 968) (Block.part data18_6 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2926 968 (by decide +kernel)) (Block.ok.part holds18_6 0 2786 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3010 884) (Block.part data18_5 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3010 884 (by decide +kernel)) (Block.ok.part holds18_5 0 2926 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3280 614) (Block.part data18_4 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3280 614 (by decide +kernel)) (Block.ok.part holds18_4 0 3010 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3478 416) (Block.part data18_3 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3478 416 (by decide +kernel)) (Block.ok.part holds18_3 0 3280 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3560 334) (Block.part data18_2 0 3478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3560 334 (by decide +kernel)) (Block.ok.part holds18_2 0 3478 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3509 384) (Block.part data18_1 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3509 384 (by decide +kernel)) (Block.ok.part holds18_1 0 3560 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3509)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3509 (by decide +kernel))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 3370 469) data17_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3370 469 (by decide +kernel)) holds17_12)

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 2922 917) (Block.part data17_11 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2922 917 (by decide +kernel)) (Block.ok.part holds17_11 0 3370 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 2430 1409) (Block.part data17_10 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2430 1409 (by decide +kernel)) (Block.ok.part holds17_10 0 2922 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 2098 1741) (Block.part data17_9 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2098 1741 (by decide +kernel)) (Block.ok.part holds17_9 0 2430 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 1636 2203) (Block.part data17_8 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1636 2203 (by decide +kernel)) (Block.ok.part holds17_8 0 2098 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 1391 2447) (Block.part data17_7 0 1636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1391 2447 (by decide +kernel)) (Block.ok.part holds17_7 0 1636 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 1159 2680) (Block.part data17_6 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1159 2680 (by decide +kernel)) (Block.ok.part holds17_6 0 1391 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 865 2974) (Block.part data17_5 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 865 2974 (by decide +kernel)) (Block.ok.part holds17_5 0 1159 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 608 3231) (Block.part data17_4 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 608 3231 (by decide +kernel)) (Block.ok.part holds17_4 0 865 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 364 3475) (Block.part data17_3 0 608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 364 3475 (by decide +kernel)) (Block.ok.part holds17_3 0 608 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 144 3695) (Block.part data17_2 0 364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 144 3695 (by decide +kernel)) (Block.ok.part holds17_2 0 364 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 144 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 2895 964) data16_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2895 964 (by decide +kernel)) holds16_11)

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 1914 1946) (Block.part data16_10 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1914 1946 (by decide +kernel)) (Block.ok.part holds16_10 0 2895 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 928 2931) (Block.part data16_9 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 928 2931 (by decide +kernel)) (Block.ok.part holds16_9 0 1914 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 63 3797) (Block.part data16_8 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 63 3797 (by decide +kernel)) (Block.ok.part holds16_8 0 928 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3136 723) (Block.add data16_6 (Block.part data16_7 0 63)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3136 723 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 63 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2354 1506) (Block.part data16_5 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2354 1506 (by decide +kernel)) (Block.ok.part holds16_5 0 3136 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1694 2165) (Block.part data16_4 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1694 2165 (by decide +kernel)) (Block.ok.part holds16_4 0 2354 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 994 2866) (Block.part data16_3 0 1694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 994 2866 (by decide +kernel)) (Block.ok.part holds16_3 0 1694 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 406 3453) (Block.part data16_2 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 406 3453 (by decide +kernel)) (Block.ok.part holds16_2 0 994 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 406 (by decide +kernel)))
