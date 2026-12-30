module

public import PeakReview.Proofs.Edge16S034.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,113 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_13 259 3688) (Block.part data16_14 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 259 3688 (by decide +kernel)) (Block.ok.part holds16_14 0 2033 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 2501 1446) (Block.add data16_12 (Block.part data16_13 0 259)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2501 1446 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 259 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 797 3151) (Block.part data16_11 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 797 3151 (by decide +kernel)) (Block.ok.part holds16_11 0 2501 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2973 975) (Block.add data16_9 (Block.part data16_10 0 797)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2973 975 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 797 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1205 2742) (Block.part data16_8 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1205 2742 (by decide +kernel)) (Block.ok.part holds16_8 0 2973 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3395 552) (Block.add data16_6 (Block.part data16_7 0 1205)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3395 552 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1205 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1715 2233) (Block.part data16_5 0 3395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1715 2233 (by decide +kernel)) (Block.ok.part holds16_5 0 3395 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3859 89) (Block.add data16_3 (Block.part data16_4 0 1715)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3859 89 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1715 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 2047 1900) (Block.part data16_2 0 3859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 2047 1900 (by decide +kernel)) (Block.ok.part holds16_2 0 3859 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 2047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 2047 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 2379 1593) data15_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2379 1593 (by decide +kernel)) holds15_15)

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 824 3148) (Block.part data15_14 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 824 3148 (by decide +kernel)) (Block.ok.part holds15_14 0 2379 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 3154 819) (Block.add data15_12 (Block.part data15_13 0 824)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3154 819 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 824 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 1460 2512) (Block.part data15_11 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1460 2512 (by decide +kernel)) (Block.ok.part holds15_11 0 3154 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 3642 330) (Block.add data15_9 (Block.part data15_10 0 1460)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3642 330 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 1460 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1840 2133) (Block.part data15_8 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1840 2133 (by decide +kernel)) (Block.ok.part holds15_8 0 3642 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_6 12 3960) (Block.part data15_7 0 1840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 12 3960 (by decide +kernel)) (Block.ok.part holds15_7 0 1840 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 2100 1872) (Block.add data15_5 (Block.part data15_6 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2100 1872 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 12 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_3 74 3899) (Block.part data15_4 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 74 3899 (by decide +kernel)) (Block.ok.part holds15_4 0 2100 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 2046 1926) (Block.add data15_2 (Block.part data15_3 0 74)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 2046 1926 (by decide +kernel)) (Block.ok.add holds15_2 (Block.ok.part holds15_3 0 74 (by decide +kernel))))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 2046 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 2686 1302) data14_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2686 1302 (by decide +kernel)) holds14_10)

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1303 2685) (Block.part data14_9 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1303 2685 (by decide +kernel)) (Block.ok.part holds14_9 0 2686 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3765 223) (Block.add data14_7 (Block.part data14_8 0 1303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3765 223 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 1303 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2267 1720) (Block.part data14_6 0 3765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2267 1720 (by decide +kernel)) (Block.ok.part holds14_6 0 3765 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 748 3240) (Block.part data14_5 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 748 3240 (by decide +kernel)) (Block.ok.part holds14_5 0 2267 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3239 749) (Block.add data14_3 (Block.part data14_4 0 748)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3239 749 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 748 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1665 2323) (Block.part data14_2 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1665 2323 (by decide +kernel)) (Block.ok.part holds14_2 0 3239 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1665 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3526 428) data13_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3526 428 (by decide +kernel)) holds13_7)

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3057 897) (Block.part data13_6 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3057 897 (by decide +kernel)) (Block.ok.part holds13_6 0 3526 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2345 1609) (Block.part data13_5 0 3057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2345 1609 (by decide +kernel)) (Block.ok.part holds13_5 0 3057 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1742 2212) (Block.part data13_4 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1742 2212 (by decide +kernel)) (Block.ok.part holds13_4 0 2345 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1125 2829) (Block.part data13_3 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1125 2829 (by decide +kernel)) (Block.ok.part holds13_3 0 1742 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 560 3394) (Block.part data13_2 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 560 3394 (by decide +kernel)) (Block.ok.part holds13_2 0 1125 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 560 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3576 111) data12_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3576 111 (by decide +kernel)) holds12_6)

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3232 455) (Block.part data12_5 0 3576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3232 455 (by decide +kernel)) (Block.ok.part holds12_5 0 3576 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2660 1028) (Block.part data12_4 0 3232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2660 1028 (by decide +kernel)) (Block.ok.part holds12_4 0 3232 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1913 1774) (Block.part data12_3 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1913 1774 (by decide +kernel)) (Block.ok.part holds12_3 0 2660 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 1012 2675) (Block.part data12_2 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1012 2675 (by decide +kernel)) (Block.ok.part holds12_2 0 1913 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 1012 (by decide +kernel)))
