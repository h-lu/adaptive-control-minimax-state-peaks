module

public import PeakReview.Proofs.Edge16S101.Part00079

/-! Terminal root 16. The kernel checks every transition on 164,124 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_23 427 3529) (Block.part data14_24 0 1435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 427 3529 (by decide +kernel)) (Block.ok.part holds14_24 0 1435 (by decide +kernel)))

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 3453 503) (Block.add data14_22 (Block.part data14_23 0 427)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 3453 503 (by decide +kernel)) (Block.ok.add holds14_22 (Block.ok.part holds14_23 0 427 (by decide +kernel))))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 2375 1581) (Block.part data14_21 0 3453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 2375 1581 (by decide +kernel)) (Block.ok.part holds14_21 0 3453 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_19 1382 2574) (Block.part data14_20 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 1382 2574 (by decide +kernel)) (Block.ok.part holds14_20 0 2375 (by decide +kernel)))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_18 239 3717) (Block.part data14_19 0 1382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 239 3717 (by decide +kernel)) (Block.ok.part holds14_19 0 1382 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 2794 1162) (Block.add data14_17 (Block.part data14_18 0 239)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 2794 1162 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 239 (by decide +kernel))))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_15 1381 2575) (Block.part data14_16 0 2794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 1381 2575 (by decide +kernel)) (Block.ok.part holds14_16 0 2794 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 3776 180) (Block.add data14_14 (Block.part data14_15 0 1381)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 3776 180 (by decide +kernel)) (Block.ok.add holds14_14 (Block.ok.part holds14_15 0 1381 (by decide +kernel))))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 2323 1633) (Block.part data14_13 0 3776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2323 1633 (by decide +kernel)) (Block.ok.part holds14_13 0 3776 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_11 822 3134) (Block.part data14_12 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 822 3134 (by decide +kernel)) (Block.ok.part holds14_12 0 2323 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 3320 636) (Block.add data14_10 (Block.part data14_11 0 822)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3320 636 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 822 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1737 2219) (Block.part data14_9 0 3320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1737 2219 (by decide +kernel)) (Block.ok.part holds14_9 0 3320 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_7 218 3738) (Block.part data14_8 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 218 3738 (by decide +kernel)) (Block.ok.part holds14_8 0 1737 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2555 1401) (Block.add data14_6 (Block.part data14_7 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2555 1401 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 218 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 922 3034) (Block.part data14_5 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 922 3034 (by decide +kernel)) (Block.ok.part holds14_5 0 2555 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3303 653) (Block.add data14_3 (Block.part data14_4 0 922)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3303 653 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 922 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1625 2331) (Block.part data14_2 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1625 2331 (by decide +kernel)) (Block.ok.part holds14_2 0 3303 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1625 (by decide +kernel)))

theorem holds12_18 : Block.ok 16 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_19 3845 129) data13_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 3845 129 (by decide +kernel)) holds13_20)

theorem holds12_17 : Block.ok 16 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_18 3607 367) (Block.part data13_19 0 3845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 3607 367 (by decide +kernel)) (Block.ok.part holds13_19 0 3845 (by decide +kernel)))

theorem holds12_16 : Block.ok 16 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_17 3307 667) (Block.part data13_18 0 3607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 3307 667 (by decide +kernel)) (Block.ok.part holds13_18 0 3607 (by decide +kernel)))

theorem holds12_15 : Block.ok 16 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_16 3105 869) (Block.part data13_17 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 3105 869 (by decide +kernel)) (Block.ok.part holds13_17 0 3307 (by decide +kernel)))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_15 2882 1091) (Block.part data13_16 0 3105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2882 1091 (by decide +kernel)) (Block.ok.part holds13_16 0 3105 (by decide +kernel)))

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_14 2722 1252) (Block.part data13_15 0 2882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 2722 1252 (by decide +kernel)) (Block.ok.part holds13_15 0 2882 (by decide +kernel)))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 2550 1424) (Block.part data13_14 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 2550 1424 (by decide +kernel)) (Block.ok.part holds13_14 0 2722 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 2407 1567) (Block.part data13_13 0 2550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2407 1567 (by decide +kernel)) (Block.ok.part holds13_13 0 2550 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 2274 1700) (Block.part data13_12 0 2407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2274 1700 (by decide +kernel)) (Block.ok.part holds13_12 0 2407 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 2030 1943) (Block.part data13_11 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 2030 1943 (by decide +kernel)) (Block.ok.part holds13_11 0 2274 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1796 2178) (Block.part data13_10 0 2030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1796 2178 (by decide +kernel)) (Block.ok.part holds13_10 0 2030 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 1368 2606) (Block.part data13_9 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 1368 2606 (by decide +kernel)) (Block.ok.part holds13_9 0 1796 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 937 3037) (Block.part data13_8 0 1368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 937 3037 (by decide +kernel)) (Block.ok.part holds13_8 0 1368 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 536 3438) (Block.part data13_7 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 536 3438 (by decide +kernel)) (Block.ok.part holds13_7 0 937 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3830 144) (Block.add data13_5 (Block.part data13_6 0 536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3830 144 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 536 (by decide +kernel))))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2982 992) (Block.part data13_4 0 3830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2982 992 (by decide +kernel)) (Block.ok.part holds13_4 0 3830 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2041 1933) (Block.part data13_3 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2041 1933 (by decide +kernel)) (Block.ok.part holds13_3 0 2982 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1072 2902) (Block.part data13_2 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1072 2902 (by decide +kernel)) (Block.ok.part holds13_2 0 2041 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1072 (by decide +kernel)))

theorem holds11_15 : Block.ok 16 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_17 3696 142) data12_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 3696 142 (by decide +kernel)) holds12_18)

theorem holds11_14 : Block.ok 16 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_16 3393 445) (Block.part data12_17 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3393 445 (by decide +kernel)) (Block.ok.part holds12_17 0 3696 (by decide +kernel)))

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_15 2938 900) (Block.part data12_16 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 2938 900 (by decide +kernel)) (Block.ok.part holds12_16 0 3393 (by decide +kernel)))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_14 2457 1380) (Block.part data12_15 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2457 1380 (by decide +kernel)) (Block.ok.part holds12_15 0 2938 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_13 1890 1948) (Block.part data12_14 0 2457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 1890 1948 (by decide +kernel)) (Block.ok.part holds12_14 0 2457 (by decide +kernel)))
