module

public import PeakReview.Proofs.Press8.Part00115

/-! Terminal root 8. The kernel checks every transition on 146,613 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds38_50 : Block.ok 8 data38_50 :=
  Block.pass (b := (Block.add (Block.part data39_41 3915 180) (Block.part data39_42 0 3508))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_41 3915 180 (by decide +kernel)) (Block.ok.part holds39_42 0 3508 (by decide +kernel)))

theorem holds38_49 : Block.ok 8 data38_49 :=
  Block.pass (b := (Block.part data39_41 249 3666)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_41 249 3666 (by decide +kernel))

theorem holds38_48 : Block.ok 8 data38_48 :=
  Block.pass (b := (Block.add (Block.part data39_40 598 3497) (Block.part data39_41 0 249))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_40 598 3497 (by decide +kernel)) (Block.ok.part holds39_41 0 249 (by decide +kernel)))

theorem holds38_47 : Block.ok 8 data38_47 :=
  Block.pass (b := (Block.add (Block.part data39_39 927 3167) (Block.part data39_40 0 598))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_39 927 3167 (by decide +kernel)) (Block.ok.part holds39_40 0 598 (by decide +kernel)))

theorem holds38_46 : Block.ok 8 data38_46 :=
  Block.pass (b := (Block.add (Block.part data39_38 1307 2788) (Block.part data39_39 0 927))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_38 1307 2788 (by decide +kernel)) (Block.ok.part holds39_39 0 927 (by decide +kernel)))

theorem holds38_45 : Block.ok 8 data38_45 :=
  Block.pass (b := (Block.add (Block.part data39_37 1661 2434) (Block.part data39_38 0 1307))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_37 1661 2434 (by decide +kernel)) (Block.ok.part holds39_38 0 1307 (by decide +kernel)))

theorem holds38_44 : Block.ok 8 data38_44 :=
  Block.pass (b := (Block.add (Block.part data39_36 2060 2035) (Block.part data39_37 0 1661))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_36 2060 2035 (by decide +kernel)) (Block.ok.part holds39_37 0 1661 (by decide +kernel)))

theorem holds38_43 : Block.ok 8 data38_43 :=
  Block.pass (b := (Block.add (Block.part data39_35 2597 1497) (Block.part data39_36 0 2060))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_35 2597 1497 (by decide +kernel)) (Block.ok.part holds39_36 0 2060 (by decide +kernel)))

theorem holds38_42 : Block.ok 8 data38_42 :=
  Block.pass (b := (Block.add (Block.part data39_34 3113 982) (Block.part data39_35 0 2597))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_34 3113 982 (by decide +kernel)) (Block.ok.part holds39_35 0 2597 (by decide +kernel)))

theorem holds38_41 : Block.ok 8 data38_41 :=
  Block.pass (b := (Block.add (Block.part data39_33 3616 479) (Block.part data39_34 0 3113))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_33 3616 479 (by decide +kernel)) (Block.ok.part holds39_34 0 3113 (by decide +kernel)))

theorem holds38_40 : Block.ok 8 data38_40 :=
  Block.pass (b := (Block.add (Block.part data39_32 4052 43) (Block.part data39_33 0 3616))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_32 4052 43 (by decide +kernel)) (Block.ok.part holds39_33 0 3616 (by decide +kernel)))

theorem holds38_39 : Block.ok 8 data38_39 :=
  Block.pass (b := (Block.part data39_32 510 3542)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_32 510 3542 (by decide +kernel))

theorem holds38_38 : Block.ok 8 data38_38 :=
  Block.pass (b := (Block.add (Block.part data39_31 1173 2921) (Block.part data39_32 0 510))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_31 1173 2921 (by decide +kernel)) (Block.ok.part holds39_32 0 510 (by decide +kernel)))

theorem holds38_37 : Block.ok 8 data38_37 :=
  Block.pass (b := (Block.add (Block.part data39_30 1833 2262) (Block.part data39_31 0 1173))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_30 1833 2262 (by decide +kernel)) (Block.ok.part holds39_31 0 1173 (by decide +kernel)))

theorem holds38_36 : Block.ok 8 data38_36 :=
  Block.pass (b := (Block.add (Block.part data39_29 2676 1419) (Block.part data39_30 0 1833))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_29 2676 1419 (by decide +kernel)) (Block.ok.part holds39_30 0 1833 (by decide +kernel)))

theorem holds38_35 : Block.ok 8 data38_35 :=
  Block.pass (b := (Block.add (Block.part data39_28 3403 692) (Block.part data39_29 0 2676))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_28 3403 692 (by decide +kernel)) (Block.ok.part holds39_29 0 2676 (by decide +kernel)))

theorem holds38_34 : Block.ok 8 data38_34 :=
  Block.pass (b := (Block.part data39_28 163 3240)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_28 163 3240 (by decide +kernel))

theorem holds38_33 : Block.ok 8 data38_33 :=
  Block.pass (b := (Block.add (Block.part data39_27 859 3235) (Block.part data39_28 0 163))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_27 859 3235 (by decide +kernel)) (Block.ok.part holds39_28 0 163 (by decide +kernel)))

theorem holds38_32 : Block.ok 8 data38_32 :=
  Block.pass (b := (Block.add (Block.part data39_26 1397 2698) (Block.part data39_27 0 859))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_26 1397 2698 (by decide +kernel)) (Block.ok.part holds39_27 0 859 (by decide +kernel)))

theorem holds38_31 : Block.ok 8 data38_31 :=
  Block.pass (b := (Block.add (Block.part data39_25 1919 2176) (Block.part data39_26 0 1397))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_25 1919 2176 (by decide +kernel)) (Block.ok.part holds39_26 0 1397 (by decide +kernel)))

theorem holds38_30 : Block.ok 8 data38_30 :=
  Block.pass (b := (Block.add (Block.part data39_24 2503 1592) (Block.part data39_25 0 1919))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_24 2503 1592 (by decide +kernel)) (Block.ok.part holds39_25 0 1919 (by decide +kernel)))

theorem holds38_29 : Block.ok 8 data38_29 :=
  Block.pass (b := (Block.add (Block.part data39_23 3061 1033) (Block.part data39_24 0 2503))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_23 3061 1033 (by decide +kernel)) (Block.ok.part holds39_24 0 2503 (by decide +kernel)))

theorem holds38_28 : Block.ok 8 data38_28 :=
  Block.pass (b := (Block.add (Block.part data39_22 3652 443) (Block.part data39_23 0 3061))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_22 3652 443 (by decide +kernel)) (Block.ok.part holds39_23 0 3061 (by decide +kernel)))

theorem holds38_27 : Block.ok 8 data38_27 :=
  Block.pass (b := (Block.part data39_22 151 3501)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_22 151 3501 (by decide +kernel))

theorem holds38_26 : Block.ok 8 data38_26 :=
  Block.pass (b := (Block.add (Block.part data39_21 644 3451) (Block.part data39_22 0 151))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_21 644 3451 (by decide +kernel)) (Block.ok.part holds39_22 0 151 (by decide +kernel)))

theorem holds38_25 : Block.ok 8 data38_25 :=
  Block.pass (b := (Block.add (Block.part data39_20 1207 2888) (Block.part data39_21 0 644))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_20 1207 2888 (by decide +kernel)) (Block.ok.part holds39_21 0 644 (by decide +kernel)))

theorem holds38_24 : Block.ok 8 data38_24 :=
  Block.pass (b := (Block.add (Block.part data39_19 1758 2336) (Block.part data39_20 0 1207))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_19 1758 2336 (by decide +kernel)) (Block.ok.part holds39_20 0 1207 (by decide +kernel)))

theorem holds38_23 : Block.ok 8 data38_23 :=
  Block.pass (b := (Block.add (Block.part data39_18 2425 1670) (Block.part data39_19 0 1758))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_18 2425 1670 (by decide +kernel)) (Block.ok.part holds39_19 0 1758 (by decide +kernel)))

theorem holds38_22 : Block.ok 8 data38_22 :=
  Block.pass (b := (Block.add (Block.part data39_17 3177 918) (Block.part data39_18 0 2425))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_17 3177 918 (by decide +kernel)) (Block.ok.part holds39_18 0 2425 (by decide +kernel)))

theorem holds38_21 : Block.ok 8 data38_21 :=
  Block.pass (b := (Block.add (Block.part data39_16 4010 85) (Block.part data39_17 0 3177))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_16 4010 85 (by decide +kernel)) (Block.ok.part holds39_17 0 3177 (by decide +kernel)))

theorem holds38_20 : Block.ok 8 data38_20 :=
  Block.pass (b := (Block.part data39_16 692 3318)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_16 692 3318 (by decide +kernel))

theorem holds38_19 : Block.ok 8 data38_19 :=
  Block.pass (b := (Block.add (Block.part data39_15 1517 2577) (Block.part data39_16 0 692))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_15 1517 2577 (by decide +kernel)) (Block.ok.part holds39_16 0 692 (by decide +kernel)))

theorem holds38_18 : Block.ok 8 data38_18 :=
  Block.pass (b := (Block.add (Block.part data39_14 2237 1858) (Block.part data39_15 0 1517))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_14 2237 1858 (by decide +kernel)) (Block.ok.part holds39_15 0 1517 (by decide +kernel)))

theorem holds38_17 : Block.ok 8 data38_17 :=
  Block.pass (b := (Block.add (Block.part data39_13 2914 1181) (Block.part data39_14 0 2237))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_13 2914 1181 (by decide +kernel)) (Block.ok.part holds39_14 0 2237 (by decide +kernel)))

theorem holds38_16 : Block.ok 8 data38_16 :=
  Block.pass (b := (Block.add (Block.part data39_12 3711 384) (Block.part data39_13 0 2914))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_12 3711 384 (by decide +kernel)) (Block.ok.part holds39_13 0 2914 (by decide +kernel)))

theorem holds38_15 : Block.ok 8 data38_15 :=
  Block.pass (b := (Block.part data39_12 299 3412)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_12 299 3412 (by decide +kernel))
