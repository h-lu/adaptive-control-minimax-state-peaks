module

public import PeakReview.Proofs.Edge20S000.Part00006

/-! Terminal root 20. The kernel checks every transition on 166,094 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2216 1534) (Block.part data21_1 0 761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2216 1534 (by decide +kernel)) (Block.ok.part holds21_1 0 761 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2216)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2216 (by decide +kernel))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.part data20_15 1077 2914)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 1077 2914 (by decide +kernel))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_14 1982 2008) (Block.part data20_15 0 1077))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1982 2008 (by decide +kernel)) (Block.ok.part holds20_15 0 1077 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_13 2844 1146) (Block.part data20_14 0 1982))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2844 1146 (by decide +kernel)) (Block.ok.part holds20_14 0 1982 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_12 3817 173) (Block.part data20_13 0 2844))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3817 173 (by decide +kernel)) (Block.ok.part holds20_13 0 2844 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.part data20_12 694 3123)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 694 3123 (by decide +kernel))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_11 1570 2420) (Block.part data20_12 0 694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1570 2420 (by decide +kernel)) (Block.ok.part holds20_12 0 694 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_10 2337 1654) (Block.part data20_11 0 1570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2337 1654 (by decide +kernel)) (Block.ok.part holds20_11 0 1570 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_9 3120 870) (Block.part data20_10 0 2337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3120 870 (by decide +kernel)) (Block.ok.part holds20_10 0 2337 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.part data20_9 41 3079)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 41 3079 (by decide +kernel))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 986 3004) (Block.part data20_9 0 41))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 986 3004 (by decide +kernel)) (Block.ok.part holds20_9 0 41 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 1912 2078) (Block.part data20_8 0 986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1912 2078 (by decide +kernel)) (Block.ok.part holds20_8 0 986 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 2870 1120) (Block.part data20_7 0 1912))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2870 1120 (by decide +kernel)) (Block.ok.part holds20_7 0 1912 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_5 3582 409) (Block.part data20_6 0 2870))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3582 409 (by decide +kernel)) (Block.ok.part holds20_6 0 2870 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.part data20_5 513 3069)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 513 3069 (by decide +kernel))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 1831 2159) (Block.part data20_5 0 513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1831 2159 (by decide +kernel)) (Block.ok.part holds20_5 0 513 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 3068 922) (Block.part data20_4 0 1831))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3068 922 (by decide +kernel)) (Block.ok.part holds20_4 0 1831 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_3 218 2850)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 218 2850 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 1518 2472) (Block.part data20_3 0 218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1518 2472 (by decide +kernel)) (Block.ok.part holds20_3 0 218 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3020 970) (Block.part data20_2 0 1518))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3020 970 (by decide +kernel)) (Block.ok.part holds20_2 0 1518 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.part data20_1 764 2256)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 764 2256 (by decide +kernel))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2336 1654) (Block.part data20_1 0 764))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2336 1654 (by decide +kernel)) (Block.ok.part holds20_1 0 764 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2336)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2336 (by decide +kernel))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.part data19_21 517 3418)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 517 3418 (by decide +kernel))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_20 950 2985) (Block.part data19_21 0 517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 950 2985 (by decide +kernel)) (Block.ok.part holds19_21 0 517 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_19 1475 2459) (Block.part data19_20 0 950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1475 2459 (by decide +kernel)) (Block.ok.part holds19_20 0 950 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_18 2087 1848) (Block.part data19_19 0 1475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2087 1848 (by decide +kernel)) (Block.ok.part holds19_19 0 1475 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_17 2528 1406) (Block.part data19_18 0 2087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2528 1406 (by decide +kernel)) (Block.ok.part holds19_18 0 2087 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_16 2759 1176) (Block.part data19_17 0 2528))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2759 1176 (by decide +kernel)) (Block.ok.part holds19_17 0 2528 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_15 3167 767) (Block.part data19_16 0 2759))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3167 767 (by decide +kernel)) (Block.ok.part holds19_16 0 2759 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_14 3499 436) (Block.part data19_15 0 3167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3499 436 (by decide +kernel)) (Block.ok.part holds19_15 0 3167 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.part data19_14 73 3426)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_14 73 3426 (by decide +kernel))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 747 3187) (Block.part data19_14 0 73))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 747 3187 (by decide +kernel)) (Block.ok.part holds19_14 0 73 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 1412 2523) (Block.part data19_13 0 747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1412 2523 (by decide +kernel)) (Block.ok.part holds19_13 0 747 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_11 2047 1887) (Block.part data19_12 0 1412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2047 1887 (by decide +kernel)) (Block.ok.part holds19_12 0 1412 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_10 2546 1389) (Block.part data19_11 0 2047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2546 1389 (by decide +kernel)) (Block.ok.part holds19_11 0 2047 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_9 3042 893) (Block.part data19_10 0 2546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3042 893 (by decide +kernel)) (Block.ok.part holds19_10 0 2546 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_8 3424 510) (Block.part data19_9 0 3042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3424 510 (by decide +kernel)) (Block.ok.part holds19_9 0 3042 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.part data19_8 68 3356)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 68 3356 (by decide +kernel))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 775 3160) (Block.part data19_8 0 68))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 775 3160 (by decide +kernel)) (Block.ok.part holds19_8 0 68 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_6 1666 2268) (Block.part data19_7 0 775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1666 2268 (by decide +kernel)) (Block.ok.part holds19_7 0 775 (by decide +kernel)))
