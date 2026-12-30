module

public import PeakReview.Proofs.Edge16S040.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,859 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 3006 943) (Block.part data20_12 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3006 943 (by decide +kernel)) (Block.ok.part holds20_12 0 2702 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3251 697) (Block.part data20_11 0 3006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3251 697 (by decide +kernel)) (Block.ok.part holds20_11 0 3006 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3511 438) (Block.part data20_10 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3511 438 (by decide +kernel)) (Block.ok.part holds20_10 0 3251 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3699 250) (Block.part data20_9 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3699 250 (by decide +kernel)) (Block.ok.part holds20_9 0 3511 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_8 115 3584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 115 3584 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 467 3482) (Block.part data20_8 0 115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 467 3482 (by decide +kernel)) (Block.ok.part holds20_8 0 115 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 891 3058) (Block.part data20_7 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 891 3058 (by decide +kernel)) (Block.ok.part holds20_7 0 467 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1362 2586) (Block.part data20_6 0 891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1362 2586 (by decide +kernel)) (Block.ok.part holds20_6 0 891 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1863 2086) (Block.part data20_5 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1863 2086 (by decide +kernel)) (Block.ok.part holds20_5 0 1362 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2301 1648) (Block.part data20_4 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2301 1648 (by decide +kernel)) (Block.ok.part holds20_4 0 1863 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2705 1244) (Block.part data20_3 0 2301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2705 1244 (by decide +kernel)) (Block.ok.part holds20_3 0 2301 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3129 820) (Block.part data20_2 0 2705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3129 820 (by decide +kernel)) (Block.ok.part holds20_2 0 2705 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3583 365) (Block.part data20_1 0 3129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3583 365 (by decide +kernel)) (Block.ok.part holds20_1 0 3129 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3583)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3583 (by decide +kernel))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.part data19_43 340 3684)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_43 340 3684 (by decide +kernel))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_42 732 3291) (Block.part data19_43 0 340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 732 3291 (by decide +kernel)) (Block.ok.part holds19_43 0 340 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_41 1105 2918) (Block.part data19_42 0 732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1105 2918 (by decide +kernel)) (Block.ok.part holds19_42 0 732 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_40 1502 2521) (Block.part data19_41 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1502 2521 (by decide +kernel)) (Block.ok.part holds19_41 0 1105 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_39 1830 2193) (Block.part data19_40 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 1830 2193 (by decide +kernel)) (Block.ok.part holds19_40 0 1502 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_38 2013 2010) (Block.part data19_39 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2013 2010 (by decide +kernel)) (Block.ok.part holds19_39 0 1830 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_37 2063 1960) (Block.part data19_38 0 2013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2063 1960 (by decide +kernel)) (Block.ok.part holds19_38 0 2013 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_36 2066 1957) (Block.part data19_37 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2066 1957 (by decide +kernel)) (Block.ok.part holds19_37 0 2063 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_35 2063 1960) (Block.part data19_36 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2063 1960 (by decide +kernel)) (Block.ok.part holds19_36 0 2066 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_34 1996 2027) (Block.part data19_35 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1996 2027 (by decide +kernel)) (Block.ok.part holds19_35 0 2063 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_33 1891 2132) (Block.part data19_34 0 1996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1891 2132 (by decide +kernel)) (Block.ok.part holds19_34 0 1996 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_32 1504 2519) (Block.part data19_33 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1504 2519 (by decide +kernel)) (Block.ok.part holds19_33 0 1891 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_31 1188 2835) (Block.part data19_32 0 1504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 1188 2835 (by decide +kernel)) (Block.ok.part holds19_32 0 1504 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_30 879 3144) (Block.part data19_31 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 879 3144 (by decide +kernel)) (Block.ok.part holds19_31 0 1188 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_29 512 3511) (Block.part data19_30 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 512 3511 (by decide +kernel)) (Block.ok.part holds19_30 0 879 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_28 92 3931) (Block.part data19_29 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 92 3931 (by decide +kernel)) (Block.ok.part holds19_29 0 512 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_26 3775 248) (Block.add data19_27 (Block.part data19_28 0 92)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3775 248 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 92 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_25 3549 474) (Block.part data19_26 0 3775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3549 474 (by decide +kernel)) (Block.ok.part holds19_26 0 3775 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_24 3230 793) (Block.part data19_25 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3230 793 (by decide +kernel)) (Block.ok.part holds19_25 0 3549 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 2829 1194) (Block.part data19_24 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2829 1194 (by decide +kernel)) (Block.ok.part holds19_24 0 3230 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 2496 1527) (Block.part data19_23 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2496 1527 (by decide +kernel)) (Block.ok.part holds19_23 0 2829 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 2141 1883) (Block.part data19_22 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2141 1883 (by decide +kernel)) (Block.ok.part holds19_22 0 2496 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 1855 2168) (Block.part data19_21 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1855 2168 (by decide +kernel)) (Block.ok.part holds19_21 0 2141 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 1668 2355) (Block.part data19_20 0 1855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1668 2355 (by decide +kernel)) (Block.ok.part holds19_20 0 1855 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 1474 2549) (Block.part data19_19 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1474 2549 (by decide +kernel)) (Block.ok.part holds19_19 0 1668 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 1207 2816) (Block.part data19_18 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1207 2816 (by decide +kernel)) (Block.ok.part holds19_18 0 1474 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 977 3046) (Block.part data19_17 0 1207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 977 3046 (by decide +kernel)) (Block.ok.part holds19_17 0 1207 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 761 3262) (Block.part data19_16 0 977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 761 3262 (by decide +kernel)) (Block.ok.part holds19_16 0 977 (by decide +kernel)))
