module

public import PeakReview.Proofs.Edge16S032.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,619 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S032
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3595 154) (Block.part data22_2 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3595 154 (by decide +kernel)) (Block.ok.part holds22_2 0 2622 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 800 2795)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 800 2795 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2162 1586) (Block.part data22_1 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2162 1586 (by decide +kernel)) (Block.ok.part holds22_1 0 800 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2162 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_15 902 2933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 902 2933 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 1803 2032) (Block.part data21_15 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1803 2032 (by decide +kernel)) (Block.ok.part holds21_15 0 902 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 2714 1121) (Block.part data21_14 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2714 1121 (by decide +kernel)) (Block.ok.part holds21_14 0 1803 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 3645 190) (Block.part data21_13 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3645 190 (by decide +kernel)) (Block.ok.part holds21_13 0 2714 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_12 825 2820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 825 2820 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 1937 1898) (Block.part data21_12 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1937 1898 (by decide +kernel)) (Block.ok.part holds21_12 0 825 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 3007 828) (Block.part data21_11 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3007 828 (by decide +kernel)) (Block.ok.part holds21_11 0 1937 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_10 239 2768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 239 2768 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 1141 2694) (Block.part data21_10 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1141 2694 (by decide +kernel)) (Block.ok.part holds21_10 0 239 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 1885 1950) (Block.part data21_9 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1885 1950 (by decide +kernel)) (Block.ok.part holds21_9 0 1141 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 2495 1340) (Block.part data21_8 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2495 1340 (by decide +kernel)) (Block.ok.part holds21_8 0 1885 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 3316 519) (Block.part data21_7 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3316 519 (by decide +kernel)) (Block.ok.part holds21_7 0 2495 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_6 305 3011)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 305 3011 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1195 2640) (Block.part data21_6 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1195 2640 (by decide +kernel)) (Block.ok.part holds21_6 0 305 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2044 1791) (Block.part data21_5 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2044 1791 (by decide +kernel)) (Block.ok.part holds21_5 0 1195 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2850 985) (Block.part data21_4 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2850 985 (by decide +kernel)) (Block.ok.part holds21_4 0 2044 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3326 509) (Block.part data21_3 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3326 509 (by decide +kernel)) (Block.ok.part holds21_3 0 2850 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3547 288) (Block.part data21_2 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3547 288 (by decide +kernel)) (Block.ok.part holds21_2 0 3326 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3743 91) (Block.part data21_1 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3743 91 (by decide +kernel)) (Block.ok.part holds21_1 0 3547 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3743 (by decide +kernel))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.part data20_19 242 3672)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_19 242 3672 (by decide +kernel))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 360 3554) (Block.part data20_19 0 242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 360 3554 (by decide +kernel)) (Block.ok.part holds20_19 0 242 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 537 3377) (Block.part data20_18 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 537 3377 (by decide +kernel)) (Block.ok.part holds20_18 0 360 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 758 3156) (Block.part data20_17 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 758 3156 (by decide +kernel)) (Block.ok.part holds20_17 0 537 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 1105 2809) (Block.part data20_16 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1105 2809 (by decide +kernel)) (Block.ok.part holds20_16 0 758 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 1484 2430) (Block.part data20_15 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1484 2430 (by decide +kernel)) (Block.ok.part holds20_15 0 1105 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 1802 2112) (Block.part data20_14 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1802 2112 (by decide +kernel)) (Block.ok.part holds20_14 0 1484 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2098 1816) (Block.part data20_13 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2098 1816 (by decide +kernel)) (Block.ok.part holds20_13 0 1802 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 2537 1377) (Block.part data20_12 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2537 1377 (by decide +kernel)) (Block.ok.part holds20_12 0 2098 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 2991 923) (Block.part data20_11 0 2537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2991 923 (by decide +kernel)) (Block.ok.part holds20_11 0 2537 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3332 582) (Block.part data20_10 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3332 582 (by decide +kernel)) (Block.ok.part holds20_10 0 2991 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3615 299) (Block.part data20_9 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3615 299 (by decide +kernel)) (Block.ok.part holds20_9 0 3332 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_8 95 3520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 95 3520 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 633 3281) (Block.part data20_8 0 95))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 633 3281 (by decide +kernel)) (Block.ok.part holds20_8 0 95 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1151 2763) (Block.part data20_7 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1151 2763 (by decide +kernel)) (Block.ok.part holds20_7 0 633 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1629 2285) (Block.part data20_6 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1629 2285 (by decide +kernel)) (Block.ok.part holds20_6 0 1151 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 2191 1723) (Block.part data20_5 0 1629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2191 1723 (by decide +kernel)) (Block.ok.part holds20_5 0 1629 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2783 1131) (Block.part data20_4 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2783 1131 (by decide +kernel)) (Block.ok.part holds20_4 0 2191 (by decide +kernel)))
