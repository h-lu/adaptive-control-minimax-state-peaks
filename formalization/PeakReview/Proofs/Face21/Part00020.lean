module

public import PeakReview.Proofs.Face21.Part00013

/-! Terminal root 21. The kernel checks every transition on 160,490 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face21
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_6 : Block.ok 21 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1296 2271) (Block.part data24_6 0 744))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1296 2271 (by decide +kernel)) (Block.ok.part holds24_6 0 744 (by decide +kernel)))

theorem holds23_5 : Block.ok 21 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1840 1728) (Block.part data24_5 0 1296))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1840 1728 (by decide +kernel)) (Block.ok.part holds24_5 0 1296 (by decide +kernel)))

theorem holds23_4 : Block.ok 21 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2477 1090) (Block.part data24_4 0 1840))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2477 1090 (by decide +kernel)) (Block.ok.part holds24_4 0 1840 (by decide +kernel)))

theorem holds23_3 : Block.ok 21 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2849 719) (Block.part data24_3 0 2477))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2849 719 (by decide +kernel)) (Block.ok.part holds24_3 0 2477 (by decide +kernel)))

theorem holds23_2 : Block.ok 21 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3019 548) (Block.part data24_2 0 2849))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3019 548 (by decide +kernel)) (Block.ok.part holds24_2 0 2849 (by decide +kernel)))

theorem holds23_1 : Block.ok 21 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3379 188) (Block.part data24_1 0 3019))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3379 188 (by decide +kernel)) (Block.ok.part holds24_1 0 3019 (by decide +kernel)))

theorem holds23_0 : Block.ok 21 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3379)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3379 (by decide +kernel))

theorem holds22_9 : Block.ok 21 data22_9 :=
  Block.pass (b := (Block.part data23_7 838 2617)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 838 2617 (by decide +kernel))

theorem holds22_8 : Block.ok 21 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 1604 1851) (Block.part data23_7 0 838))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1604 1851 (by decide +kernel)) (Block.ok.part holds23_7 0 838 (by decide +kernel)))

theorem holds22_7 : Block.ok 21 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2426 1028) (Block.part data23_6 0 1604))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2426 1028 (by decide +kernel)) (Block.ok.part holds23_6 0 1604 (by decide +kernel)))

theorem holds22_6 : Block.ok 21 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 3332 123) (Block.part data23_5 0 2426))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3332 123 (by decide +kernel)) (Block.ok.part holds23_5 0 2426 (by decide +kernel)))

theorem holds22_5 : Block.ok 21 data22_5 :=
  Block.pass (b := (Block.part data23_4 714 2618)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 714 2618 (by decide +kernel))

theorem holds22_4 : Block.ok 21 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1424 2031) (Block.part data23_4 0 714))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1424 2031 (by decide +kernel)) (Block.ok.part holds23_4 0 714 (by decide +kernel)))

theorem holds22_3 : Block.ok 21 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1930 1524) (Block.part data23_3 0 1424))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1930 1524 (by decide +kernel)) (Block.ok.part holds23_3 0 1424 (by decide +kernel)))

theorem holds22_2 : Block.ok 21 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2459 996) (Block.part data23_2 0 1930))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2459 996 (by decide +kernel)) (Block.ok.part holds23_2 0 1930 (by decide +kernel)))

theorem holds22_1 : Block.ok 21 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2929 525) (Block.part data23_1 0 2459))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2929 525 (by decide +kernel)) (Block.ok.part holds23_1 0 2459 (by decide +kernel)))

theorem holds22_0 : Block.ok 21 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2929)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2929 (by decide +kernel))

theorem holds21_10 : Block.ok 21 data21_10 :=
  Block.pass (b := (Block.part data22_9 426 2925)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 426 2925 (by decide +kernel))

theorem holds21_9 : Block.ok 21 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 681 2670) (Block.part data22_9 0 426))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 681 2670 (by decide +kernel)) (Block.ok.part holds22_9 0 426 (by decide +kernel)))

theorem holds21_8 : Block.ok 21 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 1101 2249) (Block.part data22_8 0 681))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1101 2249 (by decide +kernel)) (Block.ok.part holds22_8 0 681 (by decide +kernel)))

theorem holds21_7 : Block.ok 21 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1352 1999) (Block.part data22_7 0 1101))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1352 1999 (by decide +kernel)) (Block.ok.part holds22_7 0 1101 (by decide +kernel)))

theorem holds21_6 : Block.ok 21 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1491 1859) (Block.part data22_6 0 1352))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1491 1859 (by decide +kernel)) (Block.ok.part holds22_6 0 1352 (by decide +kernel)))

theorem holds21_5 : Block.ok 21 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1793 1558) (Block.part data22_5 0 1491))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1793 1558 (by decide +kernel)) (Block.ok.part holds22_5 0 1491 (by decide +kernel)))

theorem holds21_4 : Block.ok 21 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2073 1278) (Block.part data22_4 0 1793))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2073 1278 (by decide +kernel)) (Block.ok.part holds22_4 0 1793 (by decide +kernel)))

theorem holds21_3 : Block.ok 21 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2464 886) (Block.part data22_3 0 2073))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2464 886 (by decide +kernel)) (Block.ok.part holds22_3 0 2073 (by decide +kernel)))

theorem holds21_2 : Block.ok 21 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2710 641) (Block.part data22_2 0 2464))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2710 641 (by decide +kernel)) (Block.ok.part holds22_2 0 2464 (by decide +kernel)))

theorem holds21_1 : Block.ok 21 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2926 424) (Block.part data22_1 0 2710))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2926 424 (by decide +kernel)) (Block.ok.part holds22_1 0 2710 (by decide +kernel)))

theorem holds21_0 : Block.ok 21 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2926)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2926 (by decide +kernel))

theorem holds20_8 : Block.ok 21 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_9 2655 656) data21_10)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2655 656 (by decide +kernel)) holds21_10)

theorem holds20_7 : Block.ok 21 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_8 1940 1372) (Block.part data21_9 0 2655))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1940 1372 (by decide +kernel)) (Block.ok.part holds21_9 0 2655 (by decide +kernel)))

theorem holds20_6 : Block.ok 21 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_7 1126 2185) (Block.part data21_8 0 1940))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1126 2185 (by decide +kernel)) (Block.ok.part holds21_8 0 1940 (by decide +kernel)))

theorem holds20_5 : Block.ok 21 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_6 310 3001) (Block.part data21_7 0 1126))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 310 3001 (by decide +kernel)) (Block.ok.part holds21_7 0 1126 (by decide +kernel)))

theorem holds20_4 : Block.ok 21 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 2744 567) (Block.add data21_5 (Block.part data21_6 0 310)))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2744 567 (by decide +kernel)) (Block.ok.add holds21_5 (Block.ok.part holds21_6 0 310 (by decide +kernel))))

theorem holds20_3 : Block.ok 21 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 2182 1129) (Block.part data21_4 0 2744))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2182 1129 (by decide +kernel)) (Block.ok.part holds21_4 0 2744 (by decide +kernel)))

theorem holds20_2 : Block.ok 21 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1575 1737) (Block.part data21_3 0 2182))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1575 1737 (by decide +kernel)) (Block.ok.part holds21_3 0 2182 (by decide +kernel)))

theorem holds20_1 : Block.ok 21 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 791 2520) (Block.part data21_2 0 1575))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 791 2520 (by decide +kernel)) (Block.ok.part holds21_2 0 1575 (by decide +kernel)))

theorem holds20_0 : Block.ok 21 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 791))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 791 (by decide +kernel)))

theorem holds19_6 : Block.ok 21 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_7 2727 818) data20_8)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2727 818 (by decide +kernel)) holds20_8)

theorem holds19_5 : Block.ok 21 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_6 1660 1884) (Block.part data20_7 0 2727))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1660 1884 (by decide +kernel)) (Block.ok.part holds20_7 0 2727 (by decide +kernel)))

theorem holds19_4 : Block.ok 21 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_5 613 2932) (Block.part data20_6 0 1660))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 613 2932 (by decide +kernel)) (Block.ok.part holds20_6 0 1660 (by decide +kernel)))

theorem holds19_3 : Block.ok 21 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 3087 457) (Block.add data20_4 (Block.part data20_5 0 613)))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3087 457 (by decide +kernel)) (Block.ok.add holds20_4 (Block.ok.part holds20_5 0 613 (by decide +kernel))))

theorem holds19_2 : Block.ok 21 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 2227 1318) (Block.part data20_3 0 3087))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2227 1318 (by decide +kernel)) (Block.ok.part holds20_3 0 3087 (by decide +kernel)))

theorem holds19_1 : Block.ok 21 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1165 2380) (Block.part data20_2 0 2227))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1165 2380 (by decide +kernel)) (Block.ok.part holds20_2 0 2227 (by decide +kernel)))

theorem holds19_0 : Block.ok 21 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1165))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1165 (by decide +kernel)))

theorem holds18_4 : Block.ok 21 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 1978 1511) data19_6)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1978 1511 (by decide +kernel)) holds19_6)

theorem holds18_3 : Block.ok 21 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 371 3119) (Block.part data19_5 0 1978))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 371 3119 (by decide +kernel)) (Block.ok.part holds19_5 0 1978 (by decide +kernel)))

theorem holds18_2 : Block.ok 21 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2442 1048) (Block.add data19_3 (Block.part data19_4 0 371)))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2442 1048 (by decide +kernel)) (Block.ok.add holds19_3 (Block.ok.part holds19_4 0 371 (by decide +kernel))))
