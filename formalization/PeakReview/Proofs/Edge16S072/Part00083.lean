module

public import PeakReview.Proofs.Edge16S072.Part00076

/-! Terminal root 16. The kernel checks every transition on 161,971 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 3326 685) (Block.add data14_19 (Block.part data14_20 0 711)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 3326 685 (by decide +kernel)) (Block.ok.add holds14_19 (Block.ok.part holds14_20 0 711 (by decide +kernel))))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 2072 1939) (Block.part data14_18 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 2072 1939 (by decide +kernel)) (Block.ok.part holds14_18 0 3326 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 685 3326) (Block.part data14_17 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 685 3326 (by decide +kernel)) (Block.ok.part holds14_17 0 2072 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 3252 759) (Block.add data14_15 (Block.part data14_16 0 685)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3252 759 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 685 (by decide +kernel))))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1888 2123) (Block.part data14_14 0 3252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1888 2123 (by decide +kernel)) (Block.ok.part holds14_14 0 3252 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 414 3597) (Block.part data14_13 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 414 3597 (by decide +kernel)) (Block.ok.part holds14_13 0 1888 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3009 1002) (Block.add data14_11 (Block.part data14_12 0 414)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3009 1002 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 414 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1665 2346) (Block.part data14_10 0 3009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1665 2346 (by decide +kernel)) (Block.ok.part holds14_10 0 3009 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 396 3615) (Block.part data14_9 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 396 3615 (by decide +kernel)) (Block.ok.part holds14_9 0 1665 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3049 962) (Block.add data14_7 (Block.part data14_8 0 396)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3049 962 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 396 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1589 2422) (Block.part data14_6 0 3049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1589 2422 (by decide +kernel)) (Block.ok.part holds14_6 0 3049 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 193 3818) (Block.part data14_5 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 193 3818 (by decide +kernel)) (Block.ok.part holds14_5 0 1589 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2817 1194) (Block.add data14_3 (Block.part data14_4 0 193)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2817 1194 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 193 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1494 2517) (Block.part data14_2 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1494 2517 (by decide +kernel)) (Block.ok.part holds14_2 0 2817 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1494 (by decide +kernel)))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 3303 607) data13_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 3303 607 (by decide +kernel)) holds13_17)

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 2688 1222) (Block.part data13_16 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2688 1222 (by decide +kernel)) (Block.ok.part holds13_16 0 3303 (by decide +kernel)))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 1889 2021) (Block.part data13_15 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1889 2021 (by decide +kernel)) (Block.ok.part holds13_15 0 2688 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 1075 2836) (Block.part data13_14 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 1075 2836 (by decide +kernel)) (Block.ok.part holds13_14 0 1889 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 210 3700) (Block.part data13_13 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 210 3700 (by decide +kernel)) (Block.ok.part holds13_13 0 1075 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 3283 627) (Block.add data13_11 (Block.part data13_12 0 210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3283 627 (by decide +kernel)) (Block.ok.add holds13_11 (Block.ok.part holds13_12 0 210 (by decide +kernel))))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 2477 1433) (Block.part data13_10 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 2477 1433 (by decide +kernel)) (Block.ok.part holds13_10 0 3283 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 1710 2201) (Block.part data13_9 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 1710 2201 (by decide +kernel)) (Block.ok.part holds13_9 0 2477 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1008 2902) (Block.part data13_8 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1008 2902 (by decide +kernel)) (Block.ok.part holds13_8 0 1710 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 234 3676) (Block.part data13_7 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 234 3676 (by decide +kernel)) (Block.ok.part holds13_7 0 1008 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3334 577) (Block.add data13_5 (Block.part data13_6 0 234)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3334 577 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 234 (by decide +kernel))))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2432 1478) (Block.part data13_4 0 3334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2432 1478 (by decide +kernel)) (Block.ok.part holds13_4 0 3334 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1618 2292) (Block.part data13_3 0 2432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1618 2292 (by decide +kernel)) (Block.ok.part holds13_3 0 2432 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 798 3112) (Block.part data13_2 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 798 3112 (by decide +kernel)) (Block.ok.part holds13_2 0 1618 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 798 (by decide +kernel)))

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.part data12_14 325 3510)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_14 325 3510 (by decide +kernel))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 518 3317) (Block.part data12_14 0 325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 518 3317 (by decide +kernel)) (Block.ok.part holds12_14 0 325 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 569 3265) (Block.part data12_13 0 518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 569 3265 (by decide +kernel)) (Block.ok.part holds12_13 0 518 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 267 3568) (Block.part data12_12 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 267 3568 (by decide +kernel)) (Block.ok.part holds12_12 0 569 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 3819 16) (Block.add data12_10 (Block.part data12_11 0 267)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3819 16 (by decide +kernel)) (Block.ok.add holds12_10 (Block.ok.part holds12_11 0 267 (by decide +kernel))))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 3545 289) (Block.part data12_9 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 3545 289 (by decide +kernel)) (Block.ok.part holds12_9 0 3819 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 3213 622) (Block.part data12_8 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 3213 622 (by decide +kernel)) (Block.ok.part holds12_8 0 3545 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 2821 1013) (Block.part data12_7 0 3213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 2821 1013 (by decide +kernel)) (Block.ok.part holds12_7 0 3213 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 2361 1474) (Block.part data12_6 0 2821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2361 1474 (by decide +kernel)) (Block.ok.part holds12_6 0 2821 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1798 2036) (Block.part data12_5 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1798 2036 (by decide +kernel)) (Block.ok.part holds12_5 0 2361 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1384 2451) (Block.part data12_4 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1384 2451 (by decide +kernel)) (Block.ok.part holds12_4 0 1798 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 928 2906) (Block.part data12_3 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 928 2906 (by decide +kernel)) (Block.ok.part holds12_3 0 1384 (by decide +kernel)))
