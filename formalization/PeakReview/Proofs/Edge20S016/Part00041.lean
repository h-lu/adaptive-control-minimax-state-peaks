module

public import PeakReview.Proofs.Edge20S016.Part00034

/-! Terminal root 20. The kernel checks every transition on 167,356 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_64 : Block.ok 20 data16_64 :=
  Block.pass (b := (Block.add (Block.part data17_70 3714 305) data17_71)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_70 3714 305 (by decide +kernel)) holds17_71)

theorem holds16_63 : Block.ok 20 data16_63 :=
  Block.pass (b := (Block.add (Block.part data17_69 3461 559) (Block.part data17_70 0 3714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_69 3461 559 (by decide +kernel)) (Block.ok.part holds17_70 0 3714 (by decide +kernel)))

theorem holds16_62 : Block.ok 20 data16_62 :=
  Block.pass (b := (Block.add (Block.part data17_68 3164 855) (Block.part data17_69 0 3461))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_68 3164 855 (by decide +kernel)) (Block.ok.part holds17_69 0 3461 (by decide +kernel)))

theorem holds16_61 : Block.ok 20 data16_61 :=
  Block.pass (b := (Block.add (Block.part data17_67 2949 1071) (Block.part data17_68 0 3164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_67 2949 1071 (by decide +kernel)) (Block.ok.part holds17_68 0 3164 (by decide +kernel)))

theorem holds16_60 : Block.ok 20 data16_60 :=
  Block.pass (b := (Block.add (Block.part data17_66 2808 1211) (Block.part data17_67 0 2949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_66 2808 1211 (by decide +kernel)) (Block.ok.part holds17_67 0 2949 (by decide +kernel)))

theorem holds16_59 : Block.ok 20 data16_59 :=
  Block.pass (b := (Block.add (Block.part data17_65 2655 1365) (Block.part data17_66 0 2808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_65 2655 1365 (by decide +kernel)) (Block.ok.part holds17_66 0 2808 (by decide +kernel)))

theorem holds16_58 : Block.ok 20 data16_58 :=
  Block.pass (b := (Block.add (Block.part data17_64 2505 1514) (Block.part data17_65 0 2655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_64 2505 1514 (by decide +kernel)) (Block.ok.part holds17_65 0 2655 (by decide +kernel)))

theorem holds16_57 : Block.ok 20 data16_57 :=
  Block.pass (b := (Block.add (Block.part data17_63 2312 1707) (Block.part data17_64 0 2505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_63 2312 1707 (by decide +kernel)) (Block.ok.part holds17_64 0 2505 (by decide +kernel)))

theorem holds16_56 : Block.ok 20 data16_56 :=
  Block.pass (b := (Block.add (Block.part data17_62 2109 1911) (Block.part data17_63 0 2312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 2109 1911 (by decide +kernel)) (Block.ok.part holds17_63 0 2312 (by decide +kernel)))

theorem holds16_55 : Block.ok 20 data16_55 :=
  Block.pass (b := (Block.add (Block.part data17_61 1932 2087) (Block.part data17_62 0 2109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_61 1932 2087 (by decide +kernel)) (Block.ok.part holds17_62 0 2109 (by decide +kernel)))

theorem holds16_54 : Block.ok 20 data16_54 :=
  Block.pass (b := (Block.add (Block.part data17_60 1939 2081) (Block.part data17_61 0 1932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_60 1939 2081 (by decide +kernel)) (Block.ok.part holds17_61 0 1932 (by decide +kernel)))

theorem holds16_53 : Block.ok 20 data16_53 :=
  Block.pass (b := (Block.add (Block.part data17_59 1857 2162) (Block.part data17_60 0 1939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 1857 2162 (by decide +kernel)) (Block.ok.part holds17_60 0 1939 (by decide +kernel)))

theorem holds16_52 : Block.ok 20 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_58 1731 2289) (Block.part data17_59 0 1857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_58 1731 2289 (by decide +kernel)) (Block.ok.part holds17_59 0 1857 (by decide +kernel)))

theorem holds16_51 : Block.ok 20 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_57 1575 2444) (Block.part data17_58 0 1731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_57 1575 2444 (by decide +kernel)) (Block.ok.part holds17_58 0 1731 (by decide +kernel)))

theorem holds16_50 : Block.ok 20 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_56 1401 2619) (Block.part data17_57 0 1575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 1401 2619 (by decide +kernel)) (Block.ok.part holds17_57 0 1575 (by decide +kernel)))

theorem holds16_49 : Block.ok 20 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_55 1043 2976) (Block.part data17_56 0 1401))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 1043 2976 (by decide +kernel)) (Block.ok.part holds17_56 0 1401 (by decide +kernel)))

theorem holds16_48 : Block.ok 20 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_54 673 3346) (Block.part data17_55 0 1043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 673 3346 (by decide +kernel)) (Block.ok.part holds17_55 0 1043 (by decide +kernel)))

theorem holds16_47 : Block.ok 20 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_53 260 3760) (Block.part data17_54 0 673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 260 3760 (by decide +kernel)) (Block.ok.part holds17_54 0 673 (by decide +kernel)))

theorem holds16_46 : Block.ok 20 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_51 3803 217) (Block.add data17_52 (Block.part data17_53 0 260)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 3803 217 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 260 (by decide +kernel))))

theorem holds16_45 : Block.ok 20 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_50 3375 644) (Block.part data17_51 0 3803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 3375 644 (by decide +kernel)) (Block.ok.part holds17_51 0 3803 (by decide +kernel)))

theorem holds16_44 : Block.ok 20 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_49 2885 1135) (Block.part data17_50 0 3375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 2885 1135 (by decide +kernel)) (Block.ok.part holds17_50 0 3375 (by decide +kernel)))

theorem holds16_43 : Block.ok 20 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_48 2569 1450) (Block.part data17_49 0 2885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 2569 1450 (by decide +kernel)) (Block.ok.part holds17_49 0 2885 (by decide +kernel)))

theorem holds16_42 : Block.ok 20 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_47 2230 1790) (Block.part data17_48 0 2569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 2230 1790 (by decide +kernel)) (Block.ok.part holds17_48 0 2569 (by decide +kernel)))

theorem holds16_41 : Block.ok 20 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_46 1852 2167) (Block.part data17_47 0 2230))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 1852 2167 (by decide +kernel)) (Block.ok.part holds17_47 0 2230 (by decide +kernel)))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_45 1493 2526) (Block.part data17_46 0 1852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 1493 2526 (by decide +kernel)) (Block.ok.part holds17_46 0 1852 (by decide +kernel)))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_44 1207 2813) (Block.part data17_45 0 1493))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 1207 2813 (by decide +kernel)) (Block.ok.part holds17_45 0 1493 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_43 763 3256) (Block.part data17_44 0 1207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 763 3256 (by decide +kernel)) (Block.ok.part holds17_44 0 1207 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_42 387 3633) (Block.part data17_43 0 763))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 387 3633 (by decide +kernel)) (Block.ok.part holds17_43 0 763 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_41 58 3961) (Block.part data17_42 0 387))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 58 3961 (by decide +kernel)) (Block.ok.part holds17_42 0 387 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_39 3721 298) (Block.add data17_40 (Block.part data17_41 0 58)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 3721 298 (by decide +kernel)) (Block.ok.add holds17_40 (Block.ok.part holds17_41 0 58 (by decide +kernel))))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_38 3329 691) (Block.part data17_39 0 3721))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3329 691 (by decide +kernel)) (Block.ok.part holds17_39 0 3721 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_37 2963 1056) (Block.part data17_38 0 3329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 2963 1056 (by decide +kernel)) (Block.ok.part holds17_38 0 3329 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_36 2382 1637) (Block.part data17_37 0 2963))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 2382 1637 (by decide +kernel)) (Block.ok.part holds17_37 0 2963 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_35 1781 2239) (Block.part data17_36 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 1781 2239 (by decide +kernel)) (Block.ok.part holds17_36 0 2382 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_34 1196 2823) (Block.part data17_35 0 1781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1196 2823 (by decide +kernel)) (Block.ok.part holds17_35 0 1781 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_33 612 3408) (Block.part data17_34 0 1196))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 612 3408 (by decide +kernel)) (Block.ok.part holds17_34 0 1196 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_32 17 4002) (Block.part data17_33 0 612))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 17 4002 (by decide +kernel)) (Block.ok.part holds17_33 0 612 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_30 3369 650) (Block.add data17_31 (Block.part data17_32 0 17)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3369 650 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 17 (by decide +kernel))))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_29 2643 1377) (Block.part data17_30 0 3369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2643 1377 (by decide +kernel)) (Block.ok.part holds17_30 0 3369 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_28 1956 2063) (Block.part data17_29 0 2643))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1956 2063 (by decide +kernel)) (Block.ok.part holds17_29 0 2643 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_27 1309 2710) (Block.part data17_28 0 1956))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1309 2710 (by decide +kernel)) (Block.ok.part holds17_28 0 1956 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_26 732 3288) (Block.part data17_27 0 1309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 732 3288 (by decide +kernel)) (Block.ok.part holds17_27 0 1309 (by decide +kernel)))
