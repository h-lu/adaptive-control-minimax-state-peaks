module

public import PeakReview.Proofs.Edge16S037.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,702 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_4 1741 2232) (Block.part data26_5 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1741 2232 (by decide +kernel)) (Block.ok.part holds26_5 0 248 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_3 3531 442) (Block.part data26_4 0 1741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3531 442 (by decide +kernel)) (Block.ok.part holds26_4 0 1741 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.part data26_3 1355 2176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 1355 2176 (by decide +kernel))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_2 3152 821) (Block.part data26_3 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3152 821 (by decide +kernel)) (Block.ok.part holds26_3 0 1355 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.part data26_2 902 2250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 902 2250 (by decide +kernel))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2552 1421) (Block.part data26_2 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2552 1421 (by decide +kernel)) (Block.ok.part holds26_2 0 902 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part data26_1 132 2420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 132 2420 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1898 2074) (Block.part data26_1 0 132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1898 2074 (by decide +kernel)) (Block.ok.part holds26_1 0 132 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1898)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1898 (by decide +kernel))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.part data25_21 732 3130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_21 732 3130 (by decide +kernel))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_20 1394 2467) (Block.part data25_21 0 732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1394 2467 (by decide +kernel)) (Block.ok.part holds25_21 0 732 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_19 2071 1790) (Block.part data25_20 0 1394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2071 1790 (by decide +kernel)) (Block.ok.part holds25_20 0 1394 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_18 2481 1380) (Block.part data25_19 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2481 1380 (by decide +kernel)) (Block.ok.part holds25_19 0 2071 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_17 2793 1068) (Block.part data25_18 0 2481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 2793 1068 (by decide +kernel)) (Block.ok.part holds25_18 0 2481 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_16 2898 963) (Block.part data25_17 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 2898 963 (by decide +kernel)) (Block.ok.part holds25_17 0 2793 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_15 3175 686) (Block.part data25_16 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3175 686 (by decide +kernel)) (Block.ok.part holds25_16 0 2898 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_14 3240 622) (Block.part data25_15 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3240 622 (by decide +kernel)) (Block.ok.part holds25_15 0 3175 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_13 3247 614) (Block.part data25_14 0 3240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3247 614 (by decide +kernel)) (Block.ok.part holds25_14 0 3240 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_12 3238 623) (Block.part data25_13 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3238 623 (by decide +kernel)) (Block.ok.part holds25_13 0 3247 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_11 3559 302) (Block.part data25_12 0 3238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 3559 302 (by decide +kernel)) (Block.ok.part holds25_12 0 3238 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.part data25_11 71 3488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_11 71 3488 (by decide +kernel))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_10 385 3476) (Block.part data25_11 0 71))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 385 3476 (by decide +kernel)) (Block.ok.part holds25_11 0 71 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_9 847 3014) (Block.part data25_10 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 847 3014 (by decide +kernel)) (Block.ok.part holds25_10 0 385 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_8 1256 2605) (Block.part data25_9 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1256 2605 (by decide +kernel)) (Block.ok.part holds25_9 0 847 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_7 1670 2192) (Block.part data25_8 0 1256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1670 2192 (by decide +kernel)) (Block.ok.part holds25_8 0 1256 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_6 2221 1640) (Block.part data25_7 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2221 1640 (by decide +kernel)) (Block.ok.part holds25_7 0 1670 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 2553 1308) (Block.part data25_6 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2553 1308 (by decide +kernel)) (Block.ok.part holds25_6 0 2221 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 2836 1025) (Block.part data25_5 0 2553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2836 1025 (by decide +kernel)) (Block.ok.part holds25_5 0 2553 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2920 941) (Block.part data25_4 0 2836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2920 941 (by decide +kernel)) (Block.ok.part holds25_4 0 2836 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 3072 789) (Block.part data25_3 0 2920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3072 789 (by decide +kernel)) (Block.ok.part holds25_3 0 2920 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2895 966) (Block.part data25_2 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2895 966 (by decide +kernel)) (Block.ok.part holds25_2 0 3072 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3207 654) (Block.part data25_1 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3207 654 (by decide +kernel)) (Block.ok.part holds25_1 0 2895 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3207 (by decide +kernel))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.part data24_23 609 3273)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_23 609 3273 (by decide +kernel))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_22 1270 2612) (Block.part data24_23 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1270 2612 (by decide +kernel)) (Block.ok.part holds24_23 0 609 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_21 1911 1970) (Block.part data24_22 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1911 1970 (by decide +kernel)) (Block.ok.part holds24_22 0 1270 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_20 2712 1170) (Block.part data24_21 0 1911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2712 1170 (by decide +kernel)) (Block.ok.part holds24_21 0 1911 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_19 3573 308) (Block.part data24_20 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3573 308 (by decide +kernel)) (Block.ok.part holds24_20 0 2712 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.part data24_19 273 3300)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_19 273 3300 (by decide +kernel))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_18 978 2904) (Block.part data24_19 0 273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 978 2904 (by decide +kernel)) (Block.ok.part holds24_19 0 273 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_17 1470 2412) (Block.part data24_18 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1470 2412 (by decide +kernel)) (Block.ok.part holds24_18 0 978 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_16 1953 1928) (Block.part data24_17 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1953 1928 (by decide +kernel)) (Block.ok.part holds24_17 0 1470 (by decide +kernel)))
