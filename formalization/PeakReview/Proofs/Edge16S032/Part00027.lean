module

public import PeakReview.Proofs.Edge16S032.Part00020

/-! Terminal root 16. The kernel checks every transition on 161,779 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S032
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1042 2953) (Block.part data18_3 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1042 2953 (by decide +kernel)) (Block.ok.part holds18_3 0 1421 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 534 3461) (Block.part data18_2 0 1042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 534 3461 (by decide +kernel)) (Block.ok.part holds18_2 0 1042 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 534 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_17 3111 918) data17_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3111 918 (by decide +kernel)) holds17_18)

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 2176 1853) (Block.part data17_17 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2176 1853 (by decide +kernel)) (Block.ok.part holds17_17 0 3111 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 1237 2791) (Block.part data17_16 0 2176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1237 2791 (by decide +kernel)) (Block.ok.part holds17_16 0 2176 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 357 3672) (Block.part data17_15 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 357 3672 (by decide +kernel)) (Block.ok.part holds17_15 0 1237 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3591 438) (Block.add data17_13 (Block.part data17_14 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3591 438 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 357 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2884 1144) (Block.part data17_12 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2884 1144 (by decide +kernel)) (Block.ok.part holds17_12 0 3591 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 2088 1941) (Block.part data17_11 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2088 1941 (by decide +kernel)) (Block.ok.part holds17_11 0 2884 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 1300 2729) (Block.part data17_10 0 2088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1300 2729 (by decide +kernel)) (Block.ok.part holds17_10 0 2088 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 527 3502) (Block.part data17_9 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 527 3502 (by decide +kernel)) (Block.ok.part holds17_9 0 1300 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3786 243) (Block.add data17_7 (Block.part data17_8 0 527)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3786 243 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 527 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 3048 981) (Block.part data17_6 0 3786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3048 981 (by decide +kernel)) (Block.ok.part holds17_6 0 3786 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2335 1694) (Block.part data17_5 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2335 1694 (by decide +kernel)) (Block.ok.part holds17_5 0 3048 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1738 2290) (Block.part data17_4 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1738 2290 (by decide +kernel)) (Block.ok.part holds17_4 0 2335 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1318 2711) (Block.part data17_3 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1318 2711 (by decide +kernel)) (Block.ok.part holds17_3 0 1738 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 750 3279) (Block.part data17_2 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 750 3279 (by decide +kernel)) (Block.ok.part holds17_2 0 1318 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 750 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_14 3048 869) data16_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3048 869 (by decide +kernel)) holds16_15)

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 2031 1887) (Block.part data16_14 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2031 1887 (by decide +kernel)) (Block.ok.part holds16_14 0 3048 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 1047 2870) (Block.part data16_13 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1047 2870 (by decide +kernel)) (Block.ok.part holds16_13 0 2031 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 86 3831) (Block.part data16_12 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 86 3831 (by decide +kernel)) (Block.ok.part holds16_12 0 1047 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 2958 959) (Block.add data16_10 (Block.part data16_11 0 86)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2958 959 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 86 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 1976 1941) (Block.part data16_9 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1976 1941 (by decide +kernel)) (Block.ok.part holds16_9 0 2958 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 950 2968) (Block.part data16_8 0 1976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 950 2968 (by decide +kernel)) (Block.ok.part holds16_8 0 1976 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 51 3866) (Block.part data16_7 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 51 3866 (by decide +kernel)) (Block.ok.part holds16_7 0 950 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2957 960) (Block.add data16_5 (Block.part data16_6 0 51)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2957 960 (by decide +kernel)) (Block.ok.add holds16_5 (Block.ok.part holds16_6 0 51 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2031 1886) (Block.part data16_4 0 2957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2031 1886 (by decide +kernel)) (Block.ok.part holds16_4 0 2957 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1397 2521) (Block.part data16_3 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1397 2521 (by decide +kernel)) (Block.ok.part holds16_3 0 2031 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 760 3157) (Block.part data16_2 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 760 3157 (by decide +kernel)) (Block.ok.part holds16_2 0 1397 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 760 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 2674 1135) data15_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2674 1135 (by decide +kernel)) holds15_12)

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 1329 2480) (Block.part data15_11 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1329 2480 (by decide +kernel)) (Block.ok.part holds15_11 0 2674 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 151 3659) (Block.part data15_10 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 151 3659 (by decide +kernel)) (Block.ok.part holds15_10 0 1329 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2795 1014) (Block.add data15_8 (Block.part data15_9 0 151)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2795 1014 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 151 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1652 2158) (Block.part data15_7 0 2795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1652 2158 (by decide +kernel)) (Block.ok.part holds15_7 0 2795 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 680 3129) (Block.part data15_6 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 680 3129 (by decide +kernel)) (Block.ok.part holds15_6 0 1652 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3318 492) (Block.add data15_4 (Block.part data15_5 0 680)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3318 492 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 680 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2210 1599) (Block.part data15_3 0 3318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2210 1599 (by decide +kernel)) (Block.ok.part holds15_3 0 3318 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1148 2661) (Block.part data15_2 0 2210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1148 2661 (by decide +kernel)) (Block.ok.part holds15_2 0 2210 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1148 (by decide +kernel)))
