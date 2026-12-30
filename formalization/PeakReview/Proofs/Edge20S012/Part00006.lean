module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S012.Data

/-! Terminal root 20. The kernel checks every transition on 163,579 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.part data27_0 1064 1104)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1064 1104 (by decide +kernel))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1064)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1064 (by decide +kernel))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_1 1160 1512)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 1160 1512 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1456 1215) (Block.part data26_1 0 1160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1456 1215 (by decide +kernel)) (Block.ok.part holds26_1 0 1160 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1456)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1456 (by decide +kernel))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.part data25_2 1432 1661)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 1432 1661 (by decide +kernel))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 2254 839) (Block.part data25_2 0 1432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2254 839 (by decide +kernel)) (Block.ok.part holds25_2 0 1432 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_0 2964 129) (Block.part data25_1 0 2254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2964 129 (by decide +kernel)) (Block.ok.part holds25_1 0 2254 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.part data25_0 1077 1887)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1077 1887 (by decide +kernel))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1077)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1077 (by decide +kernel))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.part data24_4 1085 2214)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 1085 2214 (by decide +kernel))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 2027 1272) (Block.part data24_4 0 1085))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2027 1272 (by decide +kernel)) (Block.ok.part holds24_4 0 1085 (by decide +kernel)))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2643 656) (Block.part data24_3 0 2027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2643 656 (by decide +kernel)) (Block.ok.part holds24_3 0 2027 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.part data24_2 46 2597)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 46 2597 (by decide +kernel))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 706 2593) (Block.part data24_2 0 46))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 706 2593 (by decide +kernel)) (Block.ok.part holds24_2 0 46 (by decide +kernel)))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1689 1610) (Block.part data24_1 0 706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1689 1610 (by decide +kernel)) (Block.ok.part holds24_1 0 706 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1689)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1689 (by decide +kernel))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.part data23_6 1138 2534)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 1138 2534 (by decide +kernel))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2476 1196) (Block.part data23_6 0 1138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2476 1196 (by decide +kernel)) (Block.ok.part holds23_6 0 1138 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3643 29) (Block.part data23_5 0 2476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3643 29 (by decide +kernel)) (Block.ok.part holds23_5 0 2476 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.part data23_4 1068 2575)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 1068 2575 (by decide +kernel))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 1663 2008) (Block.part data23_4 0 1068))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1663 2008 (by decide +kernel)) (Block.ok.part holds23_4 0 1068 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 2469 1203) (Block.part data23_3 0 1663))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2469 1203 (by decide +kernel)) (Block.ok.part holds23_3 0 1663 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3191 481) (Block.part data23_2 0 2469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3191 481 (by decide +kernel)) (Block.ok.part holds23_2 0 2469 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 306 2885)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 306 2885 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1868 1803) (Block.part data23_1 0 306))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1868 1803 (by decide +kernel)) (Block.ok.part holds23_1 0 306 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1868)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1868 (by decide +kernel))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.part data22_9 946 2701)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 946 2701 (by decide +kernel))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 1770 1877) (Block.part data22_9 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1770 1877 (by decide +kernel)) (Block.ok.part holds22_9 0 946 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2633 1014) (Block.part data22_8 0 1770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2633 1014 (by decide +kernel)) (Block.ok.part holds22_8 0 1770 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.part data22_7 89 2544)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 89 2544 (by decide +kernel))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 1316 2330) (Block.part data22_7 0 89))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1316 2330 (by decide +kernel)) (Block.ok.part holds22_7 0 89 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 1798 1849) (Block.part data22_6 0 1316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1798 1849 (by decide +kernel)) (Block.ok.part holds22_6 0 1316 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2383 1264) (Block.part data22_5 0 1798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2383 1264 (by decide +kernel)) (Block.ok.part holds22_5 0 1798 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 3197 449) (Block.part data22_4 0 2383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3197 449 (by decide +kernel)) (Block.ok.part holds22_4 0 2383 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_3 76 3121)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 76 3121 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 847 2800) (Block.part data22_3 0 76))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 847 2800 (by decide +kernel)) (Block.ok.part holds22_3 0 76 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1791 1856) (Block.part data22_2 0 847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1791 1856 (by decide +kernel)) (Block.ok.part holds22_2 0 847 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2594 1052) (Block.part data22_1 0 1791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2594 1052 (by decide +kernel)) (Block.ok.part holds22_1 0 1791 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2594)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2594 (by decide +kernel))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.part data21_12 1785 2229)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 1785 2229 (by decide +kernel))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_11 3603 411) (Block.part data21_12 0 1785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3603 411 (by decide +kernel)) (Block.ok.part holds21_12 0 1785 (by decide +kernel)))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.part data21_11 1182 2421)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 1182 2421 (by decide +kernel))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_10 2948 1066) (Block.part data21_11 0 1182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2948 1066 (by decide +kernel)) (Block.ok.part holds21_11 0 1182 (by decide +kernel)))
