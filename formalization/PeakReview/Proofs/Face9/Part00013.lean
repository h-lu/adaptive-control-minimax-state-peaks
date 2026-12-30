module

public import PeakReview.Proofs.Face9.Part00006

/-! Terminal root 9. The kernel checks every transition on 152,570 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face9
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_6 : Block.ok 9 data26_6 :=
  Block.pass (b := (Block.part data27_6 18 3424)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 18 3424 (by decide +kernel))

theorem holds26_5 : Block.ok 9 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_5 56 3386) (Block.part data27_6 0 18))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 56 3386 (by decide +kernel)) (Block.ok.part holds27_6 0 18 (by decide +kernel)))

theorem holds26_4 : Block.ok 9 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_4 22 3420) (Block.part data27_5 0 56))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 22 3420 (by decide +kernel)) (Block.ok.part holds27_5 0 56 (by decide +kernel)))

theorem holds26_3 : Block.ok 9 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 3415 27) (Block.add data27_3 (Block.part data27_4 0 22)))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3415 27 (by decide +kernel)) (Block.ok.add holds27_3 (Block.ok.part holds27_4 0 22 (by decide +kernel))))

theorem holds26_2 : Block.ok 9 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 3313 129) (Block.part data27_2 0 3415))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 3313 129 (by decide +kernel)) (Block.ok.part holds27_2 0 3415 (by decide +kernel)))

theorem holds26_1 : Block.ok 9 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3327 114) (Block.part data27_1 0 3313))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3327 114 (by decide +kernel)) (Block.ok.part holds27_1 0 3313 (by decide +kernel)))

theorem holds26_0 : Block.ok 9 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3327)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3327 (by decide +kernel))

theorem holds25_6 : Block.ok 9 data25_6 :=
  Block.pass (b := (Block.part data26_6 212 3052)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 212 3052 (by decide +kernel))

theorem holds25_5 : Block.ok 9 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_5 236 3028) (Block.part data26_6 0 212))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 236 3028 (by decide +kernel)) (Block.ok.part holds26_6 0 212 (by decide +kernel)))

theorem holds25_4 : Block.ok 9 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_4 175 3088) (Block.part data26_5 0 236))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 175 3088 (by decide +kernel)) (Block.ok.part holds26_5 0 236 (by decide +kernel)))

theorem holds25_3 : Block.ok 9 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 111 3153) (Block.part data26_4 0 175))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 111 3153 (by decide +kernel)) (Block.ok.part holds26_4 0 175 (by decide +kernel)))

theorem holds25_2 : Block.ok 9 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 95 3168) (Block.part data26_3 0 111))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 95 3168 (by decide +kernel)) (Block.ok.part holds26_3 0 111 (by decide +kernel)))

theorem holds25_1 : Block.ok 9 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 51 3213) (Block.part data26_2 0 95))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 51 3213 (by decide +kernel)) (Block.ok.part holds26_2 0 95 (by decide +kernel)))

theorem holds25_0 : Block.ok 9 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 51))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 51 (by decide +kernel)))

theorem holds24_6 : Block.ok 9 data24_6 :=
  Block.pass (b := (Block.part data25_6 184 2911)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 184 2911 (by decide +kernel))

theorem holds24_5 : Block.ok 9 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 144 2950) (Block.part data25_6 0 184))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 144 2950 (by decide +kernel)) (Block.ok.part holds25_6 0 184 (by decide +kernel)))

theorem holds24_4 : Block.ok 9 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 190 2904) (Block.part data25_5 0 144))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 190 2904 (by decide +kernel)) (Block.ok.part holds25_5 0 144 (by decide +kernel)))

theorem holds24_3 : Block.ok 9 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 250 2844) (Block.part data25_4 0 190))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 250 2844 (by decide +kernel)) (Block.ok.part holds25_4 0 190 (by decide +kernel)))

theorem holds24_2 : Block.ok 9 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 230 2864) (Block.part data25_3 0 250))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 230 2864 (by decide +kernel)) (Block.ok.part holds25_3 0 250 (by decide +kernel)))

theorem holds24_1 : Block.ok 9 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 196 2898) (Block.part data25_2 0 230))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 196 2898 (by decide +kernel)) (Block.ok.part holds25_2 0 230 (by decide +kernel)))

theorem holds24_0 : Block.ok 9 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 196))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 196 (by decide +kernel)))

theorem holds23_7 : Block.ok 9 data23_7 :=
  Block.pass (b := (Block.part data24_6 257 2870)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_6 257 2870 (by decide +kernel))

theorem holds23_6 : Block.ok 9 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 440 2687) (Block.part data24_6 0 257))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 440 2687 (by decide +kernel)) (Block.ok.part holds24_6 0 257 (by decide +kernel)))

theorem holds23_5 : Block.ok 9 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 826 2301) (Block.part data24_5 0 440))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 826 2301 (by decide +kernel)) (Block.ok.part holds24_5 0 440 (by decide +kernel)))

theorem holds23_4 : Block.ok 9 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1229 1898) (Block.part data24_4 0 826))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1229 1898 (by decide +kernel)) (Block.ok.part holds24_4 0 826 (by decide +kernel)))

theorem holds23_3 : Block.ok 9 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1588 1539) (Block.part data24_3 0 1229))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1588 1539 (by decide +kernel)) (Block.ok.part holds24_3 0 1229 (by decide +kernel)))

theorem holds23_2 : Block.ok 9 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1993 1134) (Block.part data24_2 0 1588))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1993 1134 (by decide +kernel)) (Block.ok.part holds24_2 0 1588 (by decide +kernel)))

theorem holds23_1 : Block.ok 9 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2498 628) (Block.part data24_1 0 1993))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2498 628 (by decide +kernel)) (Block.ok.part holds24_1 0 1993 (by decide +kernel)))

theorem holds23_0 : Block.ok 9 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2498)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2498 (by decide +kernel))

theorem holds22_7 : Block.ok 9 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 3237 46) data23_7)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3237 46 (by decide +kernel)) holds23_7)

theorem holds22_6 : Block.ok 9 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 3032 251) (Block.part data23_6 0 3237))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3032 251 (by decide +kernel)) (Block.ok.part holds23_6 0 3237 (by decide +kernel)))

theorem holds22_5 : Block.ok 9 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 3075 208) (Block.part data23_5 0 3032))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3075 208 (by decide +kernel)) (Block.ok.part holds23_5 0 3032 (by decide +kernel)))

theorem holds22_4 : Block.ok 9 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3182 101) (Block.part data23_4 0 3075))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3182 101 (by decide +kernel)) (Block.ok.part holds23_4 0 3075 (by decide +kernel)))

theorem holds22_3 : Block.ok 9 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3231 52) (Block.part data23_3 0 3182))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3231 52 (by decide +kernel)) (Block.ok.part holds23_3 0 3182 (by decide +kernel)))

theorem holds22_2 : Block.ok 9 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3237 46) (Block.part data23_2 0 3231))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3237 46 (by decide +kernel)) (Block.ok.part holds23_2 0 3231 (by decide +kernel)))

theorem holds22_1 : Block.ok 9 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3191 92) (Block.part data23_1 0 3237))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3191 92 (by decide +kernel)) (Block.ok.part holds23_1 0 3237 (by decide +kernel)))

theorem holds22_0 : Block.ok 9 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3191)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3191 (by decide +kernel))

theorem holds21_7 : Block.ok 9 data21_7 :=
  Block.pass (b := (Block.part data22_7 106 3445)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 106 3445 (by decide +kernel))

theorem holds21_6 : Block.ok 9 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 3470 80) (Block.add data22_6 (Block.part data22_7 0 106)))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3470 80 (by decide +kernel)) (Block.ok.add holds22_6 (Block.ok.part holds22_7 0 106 (by decide +kernel))))

theorem holds21_5 : Block.ok 9 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 3529 22) (Block.part data22_5 0 3470))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3529 22 (by decide +kernel)) (Block.ok.part holds22_5 0 3470 (by decide +kernel)))

theorem holds21_4 : Block.ok 9 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3509 42) (Block.part data22_4 0 3529))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3509 42 (by decide +kernel)) (Block.ok.part holds22_4 0 3529 (by decide +kernel)))

theorem holds21_3 : Block.ok 9 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3483 67) (Block.part data22_3 0 3509))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3483 67 (by decide +kernel)) (Block.ok.part holds22_3 0 3509 (by decide +kernel)))

theorem holds21_2 : Block.ok 9 data21_2 :=
  Block.pass (b := (Block.part data22_2 6 3477)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 6 3477 (by decide +kernel))

theorem holds21_1 : Block.ok 9 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3540 10) (Block.add data22_1 (Block.part data22_2 0 6)))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3540 10 (by decide +kernel)) (Block.ok.add holds22_1 (Block.ok.part holds22_2 0 6 (by decide +kernel))))

theorem holds21_0 : Block.ok 9 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3540)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3540 (by decide +kernel))

theorem holds20_6 : Block.ok 9 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 3112 391) data21_7)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3112 391 (by decide +kernel)) holds21_7)
