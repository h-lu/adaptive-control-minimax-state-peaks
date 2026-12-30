module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Press18.Data

/-! Terminal root 18. The kernel checks every transition on 163,654 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 18 := .inr (by decide)

theorem holds44_0 : Block.ok 18 data44_0 :=
  Block.pass (b := Block.empty) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds43_0 : Block.ok 18 data43_0 :=
  Block.pass (b := data44_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds44_0

theorem holds42_0 : Block.ok 18 data42_0 :=
  Block.pass (b := data43_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds43_0

theorem holds41_0 : Block.ok 18 data41_0 :=
  Block.pass (b := data42_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds42_0

theorem holds40_1 : Block.ok 18 data40_1 :=
  Block.pass (b := (Block.part data41_0 612 751)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_0 612 751 (by decide +kernel))

theorem holds40_0 : Block.ok 18 data40_0 :=
  Block.pass (b := (Block.part data41_0 0 612)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_0 0 612 (by decide +kernel))

theorem holds39_3 : Block.ok 18 data39_3 :=
  Block.pass (b := (Block.part data40_1 1048 1340)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_1 1048 1340 (by decide +kernel))

theorem holds39_2 : Block.ok 18 data39_2 :=
  Block.pass (b := (Block.add (Block.part data40_0 1718 669) (Block.part data40_1 0 1048))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_0 1718 669 (by decide +kernel)) (Block.ok.part holds40_1 0 1048 (by decide +kernel)))

theorem holds39_1 : Block.ok 18 data39_1 :=
  Block.pass (b := (Block.part data40_0 858 860)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_0 858 860 (by decide +kernel))

theorem holds39_0 : Block.ok 18 data39_0 :=
  Block.pass (b := (Block.part data40_0 0 858)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_0 0 858 (by decide +kernel))

theorem holds38_7 : Block.ok 18 data38_7 :=
  Block.pass (b := (Block.part data39_3 2018 1933)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_3 2018 1933 (by decide +kernel))

theorem holds38_6 : Block.ok 18 data38_6 :=
  Block.pass (b := (Block.add (Block.part data39_2 3622 328) (Block.part data39_3 0 2018))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_2 3622 328 (by decide +kernel)) (Block.ok.part holds39_3 0 2018 (by decide +kernel)))

theorem holds38_5 : Block.ok 18 data38_5 :=
  Block.pass (b := (Block.part data39_2 1268 2354)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_2 1268 2354 (by decide +kernel))

theorem holds38_4 : Block.ok 18 data38_4 :=
  Block.pass (b := (Block.add (Block.part data39_1 3126 825) (Block.part data39_2 0 1268))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_1 3126 825 (by decide +kernel)) (Block.ok.part holds39_2 0 1268 (by decide +kernel)))

theorem holds38_3 : Block.ok 18 data38_3 :=
  Block.pass (b := (Block.part data39_1 1756 1370)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_1 1756 1370 (by decide +kernel))

theorem holds38_2 : Block.ok 18 data38_2 :=
  Block.pass (b := (Block.add (Block.part data39_0 3909 41) (Block.part data39_1 0 1756))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_0 3909 41 (by decide +kernel)) (Block.ok.part holds39_1 0 1756 (by decide +kernel)))

theorem holds38_1 : Block.ok 18 data38_1 :=
  Block.pass (b := (Block.part data39_0 1989 1920)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 1989 1920 (by decide +kernel))

theorem holds38_0 : Block.ok 18 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 1989)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 1989 (by decide +kernel))

theorem holds37_10 : Block.ok 18 data37_10 :=
  Block.pass (b := (Block.part data38_7 1386 2493)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_7 1386 2493 (by decide +kernel))

theorem holds37_9 : Block.ok 18 data37_9 :=
  Block.pass (b := (Block.add (Block.part data38_6 2184 1694) (Block.part data38_7 0 1386))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_6 2184 1694 (by decide +kernel)) (Block.ok.part holds38_7 0 1386 (by decide +kernel)))

theorem holds37_8 : Block.ok 18 data37_8 :=
  Block.pass (b := (Block.add (Block.part data38_5 2852 1027) (Block.part data38_6 0 2184))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_5 2852 1027 (by decide +kernel)) (Block.ok.part holds38_6 0 2184 (by decide +kernel)))

theorem holds37_7 : Block.ok 18 data37_7 :=
  Block.pass (b := (Block.add (Block.part data38_4 3559 319) (Block.part data38_5 0 2852))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_4 3559 319 (by decide +kernel)) (Block.ok.part holds38_5 0 2852 (by decide +kernel)))

theorem holds37_6 : Block.ok 18 data37_6 :=
  Block.pass (b := (Block.part data38_4 573 2986)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_4 573 2986 (by decide +kernel))

theorem holds37_5 : Block.ok 18 data37_5 :=
  Block.pass (b := (Block.add (Block.part data38_3 2078 1800) (Block.part data38_4 0 573))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_3 2078 1800 (by decide +kernel)) (Block.ok.part holds38_4 0 573 (by decide +kernel)))

theorem holds37_4 : Block.ok 18 data37_4 :=
  Block.pass (b := (Block.add (Block.part data38_2 3736 143) (Block.part data38_3 0 2078))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_2 3736 143 (by decide +kernel)) (Block.ok.part holds38_3 0 2078 (by decide +kernel)))

theorem holds37_3 : Block.ok 18 data37_3 :=
  Block.pass (b := (Block.part data38_2 856 2880)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_2 856 2880 (by decide +kernel))

theorem holds37_2 : Block.ok 18 data37_2 :=
  Block.pass (b := (Block.add (Block.part data38_1 1739 2139) (Block.part data38_2 0 856))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_1 1739 2139 (by decide +kernel)) (Block.ok.part holds38_2 0 856 (by decide +kernel)))

theorem holds37_1 : Block.ok 18 data37_1 :=
  Block.pass (b := (Block.add (Block.part data38_0 2879 999) (Block.part data38_1 0 1739))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_0 2879 999 (by decide +kernel)) (Block.ok.part holds38_1 0 1739 (by decide +kernel)))

theorem holds37_0 : Block.ok 18 data37_0 :=
  Block.pass (b := (Block.part data38_0 0 2879)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 0 2879 (by decide +kernel))

theorem holds36_13 : Block.ok 18 data36_13 :=
  Block.pass (b := (Block.part data37_10 1342 2720)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_10 1342 2720 (by decide +kernel))

theorem holds36_12 : Block.ok 18 data36_12 :=
  Block.pass (b := (Block.add (Block.part data37_9 2256 1805) (Block.part data37_10 0 1342))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_9 2256 1805 (by decide +kernel)) (Block.ok.part holds37_10 0 1342 (by decide +kernel)))

theorem holds36_11 : Block.ok 18 data36_11 :=
  Block.pass (b := (Block.add (Block.part data37_8 2802 1259) (Block.part data37_9 0 2256))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_8 2802 1259 (by decide +kernel)) (Block.ok.part holds37_9 0 2256 (by decide +kernel)))

theorem holds36_10 : Block.ok 18 data36_10 :=
  Block.pass (b := (Block.add (Block.part data37_7 3371 690) (Block.part data37_8 0 2802))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_7 3371 690 (by decide +kernel)) (Block.ok.part holds37_8 0 2802 (by decide +kernel)))

theorem holds36_9 : Block.ok 18 data36_9 :=
  Block.pass (b := (Block.part data37_7 16 3355)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_7 16 3355 (by decide +kernel))

theorem holds36_8 : Block.ok 18 data36_8 :=
  Block.pass (b := (Block.add (Block.part data37_6 650 3411) (Block.part data37_7 0 16))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_6 650 3411 (by decide +kernel)) (Block.ok.part holds37_7 0 16 (by decide +kernel)))

theorem holds36_7 : Block.ok 18 data36_7 :=
  Block.pass (b := (Block.add (Block.part data37_5 1707 2354) (Block.part data37_6 0 650))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_5 1707 2354 (by decide +kernel)) (Block.ok.part holds37_6 0 650 (by decide +kernel)))

theorem holds36_6 : Block.ok 18 data36_6 :=
  Block.pass (b := (Block.add (Block.part data37_4 2929 1132) (Block.part data37_5 0 1707))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_4 2929 1132 (by decide +kernel)) (Block.ok.part holds37_5 0 1707 (by decide +kernel)))

theorem holds36_5 : Block.ok 18 data36_5 :=
  Block.pass (b := (Block.add (Block.part data37_3 4019 42) (Block.part data37_4 0 2929))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_3 4019 42 (by decide +kernel)) (Block.ok.part holds37_4 0 2929 (by decide +kernel)))

theorem holds36_4 : Block.ok 18 data36_4 :=
  Block.pass (b := (Block.part data37_3 750 3269)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_3 750 3269 (by decide +kernel))

theorem holds36_3 : Block.ok 18 data36_3 :=
  Block.pass (b := (Block.add (Block.part data37_2 1347 2714) (Block.part data37_3 0 750))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_2 1347 2714 (by decide +kernel)) (Block.ok.part holds37_3 0 750 (by decide +kernel)))

theorem holds36_2 : Block.ok 18 data36_2 :=
  Block.pass (b := (Block.add (Block.part data37_1 2080 1981) (Block.part data37_2 0 1347))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_1 2080 1981 (by decide +kernel)) (Block.ok.part holds37_2 0 1347 (by decide +kernel)))

theorem holds36_1 : Block.ok 18 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_0 3017 1044) (Block.part data37_1 0 2080))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_0 3017 1044 (by decide +kernel)) (Block.ok.part holds37_1 0 2080 (by decide +kernel)))

theorem holds36_0 : Block.ok 18 data36_0 :=
  Block.pass (b := (Block.part data37_0 0 3017)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_0 0 3017 (by decide +kernel))

theorem holds35_14 : Block.ok 18 data35_14 :=
  Block.pass (b := (Block.part data36_13 674 3184)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_13 674 3184 (by decide +kernel))

theorem holds35_13 : Block.ok 18 data35_13 :=
  Block.pass (b := (Block.add (Block.part data36_12 858 3000) (Block.part data36_13 0 674))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_12 858 3000 (by decide +kernel)) (Block.ok.part holds36_13 0 674 (by decide +kernel)))

theorem holds35_12 : Block.ok 18 data35_12 :=
  Block.pass (b := (Block.add (Block.part data36_11 539 3318) (Block.part data36_12 0 858))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_11 539 3318 (by decide +kernel)) (Block.ok.part holds36_12 0 858 (by decide +kernel)))
