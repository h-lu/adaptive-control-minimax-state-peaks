module

public import PeakReview.Proofs.Press8.Part00199

/-! Terminal root 8. The kernel checks every transition on 146,267 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_53 : Block.ok 8 data34_53 :=
  Block.pass (b := (Block.add (Block.part data35_61 1673 2396) (Block.part data35_62 0 2365))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_61 1673 2396 (by decide +kernel)) (Block.ok.part holds35_62 0 2365 (by decide +kernel)))

theorem holds34_52 : Block.ok 8 data34_52 :=
  Block.pass (b := (Block.add (Block.part data35_60 1123 2946) (Block.part data35_61 0 1673))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_60 1123 2946 (by decide +kernel)) (Block.ok.part holds35_61 0 1673 (by decide +kernel)))

theorem holds34_51 : Block.ok 8 data34_51 :=
  Block.pass (b := (Block.add (Block.part data35_59 416 3653) (Block.part data35_60 0 1123))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_59 416 3653 (by decide +kernel)) (Block.ok.part holds35_60 0 1123 (by decide +kernel)))

theorem holds34_50 : Block.ok 8 data34_50 :=
  Block.pass (b := (Block.add (Block.part data35_57 3806 263) (Block.add data35_58 (Block.part data35_59 0 416)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_57 3806 263 (by decide +kernel)) (Block.ok.add holds35_58 (Block.ok.part holds35_59 0 416 (by decide +kernel))))

theorem holds34_49 : Block.ok 8 data34_49 :=
  Block.pass (b := (Block.add (Block.part data35_56 3256 813) (Block.part data35_57 0 3806))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_56 3256 813 (by decide +kernel)) (Block.ok.part holds35_57 0 3806 (by decide +kernel)))

theorem holds34_48 : Block.ok 8 data34_48 :=
  Block.pass (b := (Block.add (Block.part data35_55 2752 1317) (Block.part data35_56 0 3256))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_55 2752 1317 (by decide +kernel)) (Block.ok.part holds35_56 0 3256 (by decide +kernel)))

theorem holds34_47 : Block.ok 8 data34_47 :=
  Block.pass (b := (Block.add (Block.part data35_54 2338 1731) (Block.part data35_55 0 2752))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_54 2338 1731 (by decide +kernel)) (Block.ok.part holds35_55 0 2752 (by decide +kernel)))

theorem holds34_46 : Block.ok 8 data34_46 :=
  Block.pass (b := (Block.add (Block.part data35_53 1932 2137) (Block.part data35_54 0 2338))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_53 1932 2137 (by decide +kernel)) (Block.ok.part holds35_54 0 2338 (by decide +kernel)))

theorem holds34_45 : Block.ok 8 data34_45 :=
  Block.pass (b := (Block.add (Block.part data35_52 1543 2526) (Block.part data35_53 0 1932))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_52 1543 2526 (by decide +kernel)) (Block.ok.part holds35_53 0 1932 (by decide +kernel)))

theorem holds34_44 : Block.ok 8 data34_44 :=
  Block.pass (b := (Block.add (Block.part data35_51 1128 2941) (Block.part data35_52 0 1543))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_51 1128 2941 (by decide +kernel)) (Block.ok.part holds35_52 0 1543 (by decide +kernel)))

theorem holds34_43 : Block.ok 8 data34_43 :=
  Block.pass (b := (Block.add (Block.part data35_50 571 3498) (Block.part data35_51 0 1128))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_50 571 3498 (by decide +kernel)) (Block.ok.part holds35_51 0 1128 (by decide +kernel)))

theorem holds34_42 : Block.ok 8 data34_42 :=
  Block.pass (b := (Block.add (Block.part data35_48 4039 30) (Block.add data35_49 (Block.part data35_50 0 571)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_48 4039 30 (by decide +kernel)) (Block.ok.add holds35_49 (Block.ok.part holds35_50 0 571 (by decide +kernel))))

theorem holds34_41 : Block.ok 8 data34_41 :=
  Block.pass (b := (Block.add (Block.part data35_47 3403 666) (Block.part data35_48 0 4039))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_47 3403 666 (by decide +kernel)) (Block.ok.part holds35_48 0 4039 (by decide +kernel)))

theorem holds34_40 : Block.ok 8 data34_40 :=
  Block.pass (b := (Block.add (Block.part data35_46 2843 1226) (Block.part data35_47 0 3403))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_46 2843 1226 (by decide +kernel)) (Block.ok.part holds35_47 0 3403 (by decide +kernel)))

theorem holds34_39 : Block.ok 8 data34_39 :=
  Block.pass (b := (Block.add (Block.part data35_45 2302 1767) (Block.part data35_46 0 2843))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_45 2302 1767 (by decide +kernel)) (Block.ok.part holds35_46 0 2843 (by decide +kernel)))

theorem holds34_38 : Block.ok 8 data34_38 :=
  Block.pass (b := (Block.add (Block.part data35_44 1758 2311) (Block.part data35_45 0 2302))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_44 1758 2311 (by decide +kernel)) (Block.ok.part holds35_45 0 2302 (by decide +kernel)))

theorem holds34_37 : Block.ok 8 data34_37 :=
  Block.pass (b := (Block.add (Block.part data35_43 1183 2886) (Block.part data35_44 0 1758))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_43 1183 2886 (by decide +kernel)) (Block.ok.part holds35_44 0 1758 (by decide +kernel)))

theorem holds34_36 : Block.ok 8 data34_36 :=
  Block.pass (b := (Block.add (Block.part data35_42 520 3549) (Block.part data35_43 0 1183))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_42 520 3549 (by decide +kernel)) (Block.ok.part holds35_43 0 1183 (by decide +kernel)))

theorem holds34_35 : Block.ok 8 data34_35 :=
  Block.pass (b := (Block.add (Block.part data35_40 3956 113) (Block.add data35_41 (Block.part data35_42 0 520)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_40 3956 113 (by decide +kernel)) (Block.ok.add holds35_41 (Block.ok.part holds35_42 0 520 (by decide +kernel))))

theorem holds34_34 : Block.ok 8 data34_34 :=
  Block.pass (b := (Block.add (Block.part data35_39 3177 892) (Block.part data35_40 0 3956))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_39 3177 892 (by decide +kernel)) (Block.ok.part holds35_40 0 3956 (by decide +kernel)))

theorem holds34_33 : Block.ok 8 data34_33 :=
  Block.pass (b := (Block.add (Block.part data35_38 2554 1515) (Block.part data35_39 0 3177))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_38 2554 1515 (by decide +kernel)) (Block.ok.part holds35_39 0 3177 (by decide +kernel)))

theorem holds34_32 : Block.ok 8 data34_32 :=
  Block.pass (b := (Block.add (Block.part data35_37 1866 2203) (Block.part data35_38 0 2554))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_37 1866 2203 (by decide +kernel)) (Block.ok.part holds35_38 0 2554 (by decide +kernel)))

theorem holds34_31 : Block.ok 8 data34_31 :=
  Block.pass (b := (Block.add (Block.part data35_36 1135 2934) (Block.part data35_37 0 1866))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_36 1135 2934 (by decide +kernel)) (Block.ok.part holds35_37 0 1866 (by decide +kernel)))

theorem holds34_30 : Block.ok 8 data34_30 :=
  Block.pass (b := (Block.add (Block.part data35_35 422 3647) (Block.part data35_36 0 1135))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_35 422 3647 (by decide +kernel)) (Block.ok.part holds35_36 0 1135 (by decide +kernel)))

theorem holds34_29 : Block.ok 8 data34_29 :=
  Block.pass (b := (Block.add (Block.part data35_33 3824 245) (Block.add data35_34 (Block.part data35_35 0 422)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_33 3824 245 (by decide +kernel)) (Block.ok.add holds35_34 (Block.ok.part holds35_35 0 422 (by decide +kernel))))

theorem holds34_28 : Block.ok 8 data34_28 :=
  Block.pass (b := (Block.add (Block.part data35_32 3039 1030) (Block.part data35_33 0 3824))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_32 3039 1030 (by decide +kernel)) (Block.ok.part holds35_33 0 3824 (by decide +kernel)))

theorem holds34_27 : Block.ok 8 data34_27 :=
  Block.pass (b := (Block.add (Block.part data35_31 2288 1781) (Block.part data35_32 0 3039))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_31 2288 1781 (by decide +kernel)) (Block.ok.part holds35_32 0 3039 (by decide +kernel)))

theorem holds34_26 : Block.ok 8 data34_26 :=
  Block.pass (b := (Block.add (Block.part data35_30 1573 2496) (Block.part data35_31 0 2288))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_30 1573 2496 (by decide +kernel)) (Block.ok.part holds35_31 0 2288 (by decide +kernel)))

theorem holds34_25 : Block.ok 8 data34_25 :=
  Block.pass (b := (Block.add (Block.part data35_29 895 3173) (Block.part data35_30 0 1573))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_29 895 3173 (by decide +kernel)) (Block.ok.part holds35_30 0 1573 (by decide +kernel)))

theorem holds34_24 : Block.ok 8 data34_24 :=
  Block.pass (b := (Block.add (Block.part data35_28 199 3870) (Block.part data35_29 0 895))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_28 199 3870 (by decide +kernel)) (Block.ok.part holds35_29 0 895 (by decide +kernel)))

theorem holds34_23 : Block.ok 8 data34_23 :=
  Block.pass (b := (Block.add (Block.part data35_26 3574 495) (Block.add data35_27 (Block.part data35_28 0 199)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_26 3574 495 (by decide +kernel)) (Block.ok.add holds35_27 (Block.ok.part holds35_28 0 199 (by decide +kernel))))

theorem holds34_22 : Block.ok 8 data34_22 :=
  Block.pass (b := (Block.add (Block.part data35_25 2924 1145) (Block.part data35_26 0 3574))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_25 2924 1145 (by decide +kernel)) (Block.ok.part holds35_26 0 3574 (by decide +kernel)))

theorem holds34_21 : Block.ok 8 data34_21 :=
  Block.pass (b := (Block.add (Block.part data35_24 2263 1806) (Block.part data35_25 0 2924))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_24 2263 1806 (by decide +kernel)) (Block.ok.part holds35_25 0 2924 (by decide +kernel)))

theorem holds34_20 : Block.ok 8 data34_20 :=
  Block.pass (b := (Block.add (Block.part data35_23 1622 2447) (Block.part data35_24 0 2263))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_23 1622 2447 (by decide +kernel)) (Block.ok.part holds35_24 0 2263 (by decide +kernel)))

theorem holds34_19 : Block.ok 8 data34_19 :=
  Block.pass (b := (Block.add (Block.part data35_22 800 3269) (Block.part data35_23 0 1622))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_22 800 3269 (by decide +kernel)) (Block.ok.part holds35_23 0 1622 (by decide +kernel)))

theorem holds34_18 : Block.ok 8 data34_18 :=
  Block.pass (b := (Block.add (Block.part data35_21 10 4059) (Block.part data35_22 0 800))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_21 10 4059 (by decide +kernel)) (Block.ok.part holds35_22 0 800 (by decide +kernel)))
