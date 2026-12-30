module

public import PeakReview.Proofs.MixM2.Part0006

/-! Mixed root 2, leaves 122636 through 140505 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrllrlllrrrrll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7366c33a733b18e618ec6cd869b66c3a6731cce60d4399b36366c1b8dc3b36366c06d363b1f07a1d9a3d0ec76a60763d0e7643a7873a80d6c6ce61b398e78763c0e66c74ce9878ec3b2743a74753a006ccd9b1b383b34766c6cc0d9b1b1d8f0e9d6439c7a0dc7a1e381adc371ce0d69ac399cc74f0e70733a6399a39c731b3003b361cc73398e674c36686763b0e63669b1a31b34d8d68e71d3a1cce70738e70d61acd8366c6b1ccd68e71b0d66c0d9b19accd31b363365a607334d9b1b18ce71b1ab498d9b1a753a3a743a74639c6346ce34d69ccc6b1a1b34cd66936666b3480
  decide +kernel

theorem part_llllllrllrlllrrrrlr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b6366e1ce360e6cdc1b371b0d9b1b36c0366cd1b1ad3668d686b4da359a6cc366c73398399c9ab51ad35a036b46ce70e6733981b3671e383673361b3639c6c6e3806b5335ad1a3a66ccd1ace6686b4d5a359ad00
  decide +kernel

theorem part_llllllrllrlllrrrrl : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llllllrllrlllrrrrll part_llllllrllrlllrrrrlr

theorem part_llllllrllrlllrrrrr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad98d9d98e839c6cd874e369c6cc0d66cd1b363669ad06cd6359ac6cb640e9ba61b358d9cce41b4d6b4c369ab356a0366e4e761ceb40d7273a39d807635b0db1ce67306e70e74e3b1d006b3a39c763a19d38b9c474e8b90d66d1ad33996c8d5c81b3639d1d3ac1cf073c34366c6cd86cd9cc3a6cd0d9b361b90366c6cacd586cd8d566ac06b97387386d8d0d9b1bb1c39b360dce1cd03669d38b4d4d5a1b34e659a9ab40dab1b3639a6c6a1b358d9b01b5cc73a0f0d99d33a637867334ed343a740e5af43035d26ba435a6eb0cd3c586cd36399b1b31cecc33d11b34d93d45c81acd68d66b40dccd1d86ccdd866bb0d86e8cf11cbc4e5a06b598d6b306d68d9a78b4d4e560d9b00
  decide +kernel

theorem part_llllllrllrlllrrrr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llllllrllrlllrrrrl part_llllllrllrlllrrrrr

theorem part_llllllrllrlllrrr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llllllrllrlllrrrl part_llllllrllrlllrrrr

theorem part_llllllrllrlllrr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llllllrllrlllrrl part_llllllrllrlllrrr

theorem part_llllllrllrlllr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llllllrllrlllrl part_llllllrllrlllrr

theorem part_llllllrllrlll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llllllrllrllll part_llllllrllrlllr

theorem part_llllllrllrllrl : start.l.l.l.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccdd1b0da2e99a6ad4d5a8e1ad1356d3631c5ab5a9ad1a3a23569b436d19c9ac5b3568b93589b4da3369b44d58d3569ad466ad626b11356a7516ad4d5a88
  decide +kernel

theorem part_llllllrllrllrrl : start.l.l.l.l.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x79b84d978b9e88c3669acd1d3ad2d9a43d8398d4d99d61b6696cd21ae8ead41ead431acc0ec9abd47a269a8755e2cd20
  decide +kernel

theorem part_llllllrllrllrrr : start.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b335d8db0738e6b606dc35b680dcdac1ce6d81f0de0736366c6cd86b4d836c6b5a1b36366cd8366c6c0e6cdb0d9874da8d99ad986d3600db1d89cc734d1cd66b43a4ed18db587278873398e71ce0d69b46d8d636c6c0da733986d720e59ce3986b4d9a66cd8c1b998eb50365b26b2d91a6b535689b53568b990e71e386cd9cc1b4d8db1b1b630738e70d9b360d74b90738e70d9ccd835a6b1b3634d9b1a0e71b1b66c1cd696b481b2d93568cd5a9ad13569ac5ad32036cec363718736c39e0de1a36b1b3667306cd36cd8359b0735ad0d747074db34359b661b360db46e206cd359a36d1d869d331b358b4d1b363ad0ec364d99d61d8723596680
  decide +kernel

theorem part_llllllrllrllrr : start.l.l.l.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llllllrllrllrrl part_llllllrllrllrrr

theorem part_llllllrllrllr : start.l.l.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llllllrllrllrl part_llllllrllrllrr

theorem part_llllllrllrll : start.l.l.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_llllllrllrlll part_llllllrllrllr

theorem part_llllllrllrlr : start.l.l.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x78cb4e6c69b139e1b17a36d0dd4783a6b46235a6a6b363966b04d5a6b49acd2e59b11d588e6b6457a88f19b89e31b935e3323b50dac6b664639b51e21d35cc8da6cb5a4369ad91b5a0d9b51e8e0d738e63781b339d1d63b350731d3cc2e758473a2e7106c6cd668d9a6e8b4d4f15a0c6cf169b0d674eb0b93c53969a8369b0e6d68474d78b4c36d5a0ce9ad6617881acd61acd59aa72ad509acd3c59a374669ac7536b34334f14f45683346b53ad197368b94c2ba6ad5450
  decide +kernel

theorem part_llllllrllrl : start.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llllllrllrll part_llllllrllrlr

theorem part_llllllrllrrlll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7a3a9d0ba7916b535a6a366c1a3751ba85cb939722da9ad46cd830e9d1d3a172e4f1722d69a9ab53586cd60e91ba8dd0b97272e45ad4d6a366c18356a74ae50
  decide +kernel

theorem part_llllllrllrrllrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d7b0e0de3671b40dad6c1f06e36b43e07939d90d673635c8e9a72d06db1b0d66cd8e366680dcae87c536d8e8da706e0366ec3a3b1c6b41e39c366d8d8d99a06b66a6b0eb1ad6681e8f178f0e1b90db31b999b0da807359cd8738d73036d1d3acc0e7706b6366d81b74369b359a0371f0e78399d9ce1ce39c01bc3766d80f1c731af38d8d806e6a3730d6b1b3636635a66ac1ad8d6c6b1ad3580db31e62b9c6738d1c1ad98db15ce339c6380db1d358da66ccd078e6c6d35a06d359ab0da6b3581cce71733631c8e6738b66c6390d66cb36351b33659b1a800e5e4de4478fa139e172f1cf0738ec1e21af4e43969b3973872d1b3340fa41d3a36d1b56840
  decide +kernel

theorem part_llllllrllrrllrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7e1371cd9b8e43b1cd973303de240fa3b83c1b8e71cd3ae61b39c30da6b98ec40e6db81ec935b6480
  decide +kernel

theorem part_llllllrllrrllr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llllllrllrrllrl part_llllllrllrrllrr

theorem part_llllllrllrrll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llllllrllrrlll part_llllllrllrrllr

theorem part_llllllrllrrlr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f7223c5f470f09dc2f0e6e39ce0da736a0f91cda0756b420fc50
  decide +kernel

theorem part_llllllrllrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llllllrllrrll part_llllllrllrrlr

theorem part_llllllrllrrr : start.l.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1fc42f91fe11e535cf1c3e0861caf917368f0c4fa31e17d1378bd173a3d022dcad46f473a1c72d186d5372d330753c8e750341f8a0
  decide +kernel

theorem part_llllllrllrr : start.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llllllrllrrl part_llllllrllrrr

theorem part_llllllrllr : start.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llllllrllrl part_llllllrllrr

theorem part_llllllrll : start.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l (by decide +kernel) part_llllllrlll part_llllllrllr

theorem part_llllllrlrll : start.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x72b4d4e569365c9cb1a6cb3963434d5aad44d5a9ad2d645a3566b34745a9ad66b0ac39a9ad469d9a359ac7336c635c835cc36d11b2d9366b1748e958d5b349b468d5acd89ab6691ad2d3a51b2d3560b55a9aac4db169a96d2b26b4d98b9b1366d14b5b169d2917486b4cd4dac9c750f436a4d566b316b49ab35968a0
  decide +kernel

theorem part_llllllrlrlrllllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1acce62d3a535355366c669ad8a6ad4a9aacd0
  decide +kernel

theorem part_llllllrlrlrlllllrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1f1c6c6cc3cce399cc353643d31d9c66c83a71ce0e69cce70e3935b14733364d4da546cd3c71b1b49b32d0d9b19a9ad2b506cd36683a974c6c6b6a98c3ab46d56a1d8ea1ccd874e8e70d61ad8d9a36b31b43a3696d3446cd8b664e94e98e959a366716a9b5a4c6b2d3360e36599a66ace5635a1355ad317486d634da9b438e9355aa5355ad25986d39b0e6c359c39cc7386a3569ad931ab4d8768d7506c6b5698da3ac6d426b34d4d5a69a8b55b4d10e71ce1a733631b2da62d691b34d369a8b55b493506b2d355a86cad4e952d669a6d4b9c2e4ea51aac3a1ab54b334d4d666d3516ad266ac6cd0cea90
  decide +kernel

theorem part_llllllrlrlrlllllrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cec3d83a69cc3d1e1ad839cc5ad236669ac6ccd8d66866ab569a89a8da6b1d6368746b4da689ca6ab54ac3d1e1ce361d38e70da1e3c366399cc46ce98d699a366b46ce60d5ac35a6b1b5a36874355ad35168758da39b435b0e6c73870d5b345d235a6a6acd3516ad5260d5a72b34d439c55d4a9d2a9ad392d5b1535b156a84
  decide +kernel

theorem part_llllllrlrlrlllllrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d33b1d5a1ec1b1b3c34753568ea6d0e35b10e671a9a6b65a6353ac6d5834e9355ac50f36a3c35c39472cd3a74785b34e6c27338b5b1035a9a9d4d0
  decide +kernel

theorem part_llllllrlrlrlllllrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e2e71e0d6ce0ec6ce9c5d8e21ead41b361d8d9ce2e643d583661b367435a6cb91b5b130d9b361ab535ce2740d66c366cc6cce546b668d66cb4c1ad80ec6d698763ac1b8e3673074dac39c3666b41b2d9366c5b63709ad6a6d10d9c6b616ccd6274b5a9b344e83b2d9b11ccb64d96cd89d6903668d5a6e370b664d6946cad4d73174987665a8d66ccb64d41b0e716c9a6c72b34732e4d963d26359726687472b34d4d5a69ac20f6366ad5c83da0d99b360ec6b55a87ac1b3581e8b670f16c3ae51d6cc87b506c6ad35aca355a98d9b546b3a835a1d5a3ab43d60d35ab1ab1b5636a1c036669a9b31ab4d31ab4d9b0d660
  decide +kernel

theorem part_llllllrlrlrlllllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlllllrlrlrl part_llllllrlrlrlllllrlrlrr

theorem part_llllllrlrlrlllllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llllllrlrlrlllllrlrll part_llllllrlrlrlllllrlrlr

theorem part_llllllrlrlrlllllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1eb0f436ce6366369b20f6387366ce1ccd03ac751d8e86b54d635ac6d40e5d473ac1b38d6c0
  decide +kernel

theorem part_llllllrlrlrlllllrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllrlrlrlllllrlrl part_llllllrlrlrlllllrlrr

theorem part_llllllrlrlrlllllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llllllrlrlrlllllrll part_llllllrlrlrlllllrlr

theorem part_llllllrlrlrlllllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6f19b1b8e872d0e56b4ae50f8f0d9ad0d9a1aae6731c6b931a83aa5b54c35a4d99cac6aa7334dc67498d95a9aa1ad518d9aa6a6cd9698d668751d26d64a6aba56692b1aa9b666c9ca359cac36ccd9365a1ad97260d9730e96d5318d9a6a6cd35a17548d5a972669a9ad368b5a4d36356685d552754a355aad256a6a8754749aae566928
  decide +kernel

theorem part_llllllrlrlrlllllrrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1bc38dc4d4d5aa5635a5668f1ce86b61cf431b2c6ad3569a8ba931cd369a2d6a4cd50d6a8ecab24
  decide +kernel

theorem part_llllllrlrlrlllllrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e3394d5d4d5153954d6cc67668d5ca8ec6b99698358d749356d35146ccba53aba54950eaa8
  decide +kernel

theorem part_llllllrlrlrlllllrrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cce62d693534e959366c66c9ad29cac6b4acd0
  decide +kernel

theorem part_llllllrlrlrlllllrrrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ec3c39d1e1ce3a703e1e1b38d9b0366cd86e4dc8d9c5b8e274b66c41ad636738b9c4d6c5b3881ab361ad9b0d9b1e38b9c4e943b1b39c5cc9b38b90366c1b3636a63669b0d9b1acc6cb64d3d260d5ad0d99a6ad1b34d636566860ec766c1ced074da39c1d8ecc39d60d9b076635ac3b346d9835a6d343ac6a766368741e3c2f1e1365b88d5a972d4da6c89d0e99d385d33a709ad2d1ea930d96e26cb7846b5362da6c9cda136ad4873a39c2e747384d6d16d236ab56a260d9b0f1e16c9b29ab69a8b4c6e4ab46cb64d68e6a78da16b9898d9b1726754ac1c3959a6a6cb9334d685aad520
  decide +kernel

theorem part_llllllrlrlrlllllrrrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x78f0ec761cec0e66e360f1ce874d3a6d078f0d6c0d9b1ab5396c86b4d8d6c5b3627a41b36366ad4356a6c6cd8b66e136b481ad35a1ad8d9ca3669ad2a3666cd86cd8d9b85d260d6c1ccd8d668d99e4c6ccd0ea3596b34d443b31b6687636d3606d8d8ec6d0758cec7543a1d8da3b1b4356a35d246cb64d968dd498dc599a3716f09b2d91ad5a9b2d44c6ce62d724e5360d68d556e2b3a9524d56b4d450
  decide +kernel

theorem part_llllllrlrlrlllllrrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llllllrlrlrlllllrrrlrrrl part_llllllrlrlrlllllrrrlrrrr

theorem part_llllllrlrlrlllllrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llllllrlrlrlllllrrrlrrl part_llllllrlrlrlllllrrrlrrr

theorem part_llllllrlrlrlllllrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrlllllrrrlrl part_llllllrlrlrlllllrrrlrr

theorem part_llllllrlrlrlllllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llllllrlrlrlllllrrrll part_llllllrlrlrlllllrrrlr

theorem part_llllllrlrlrlllllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3b9c3c0f6c740e99a6d97261d38eac0f47a1b50e66c6ec66878e398db370e637206acd668ec99a6b41b365d43a0
  decide +kernel

theorem part_llllllrlrlrlllllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llllllrlrlrlllllrrrl part_llllllrlrlrlllllrrrr

theorem part_llllllrlrlrlllllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llllllrlrlrlllllrrl part_llllllrlrlrlllllrrr

theorem part_llllllrlrlrlllllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llllllrlrlrlllllrl part_llllllrlrlrlllllrr

theorem part_llllllrlrlrlllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llllllrlrlrllllll part_llllllrlrlrlllllr

theorem part_llllllrlrlrllllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d98ea36d26d0d9b2d4d0ecd3646b5a68359a6d30e99ac6d8758da1ad0d69a6b346b34d58d99a1ab35686b35359a6a23596a6ccb645aad589ab54a36b1ab46d63686b46cce626ad9359b2335a91ab52b0ead1d61d8e86ccd874e3a70d686cd365a635a6c3666ad346cd58365a6ad0d69ac6b58da186d34b64d96a2d969ab44d56ad16874d8e6358d9a4d69b26b4d19ab52356a969a0
  decide +kernel

theorem part_llllllrlrlrllllrrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccd368dac99b1d38d839b46c736361d6c8dab65a0ec76839d1cc1ad4d68d59ad0d9cc6cd1b698db06ad06b652e4ea5d238d56a986d3993668d5a35b4c6b346d6a3686b43569ab466b34d69a2356a661ada368d9c6b60dc78d87361b335a0e5a6d1d1aad6a30da6c6b1cdb0e70d1ad358cda69b4d11ab5a3306b2d32d4d5a5b20d96ccd9a331a6b949b4da3366c6cd874748d35b5291ab58ea0
  decide +kernel

theorem part_llllllrlrlrllllrrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7760f38e9c3738e603d1d9d80ed3661b34d59b321da8ed03746d68c6e70e70f61e1d8f075a4f23a740d9cc61e36b18ea78e3a7439c74e06cd8c1acd35a8e71a6c9ccb646b435a6b651b334d64d680ece6367307da1e1d98e6c1ce39c1ce8f0e6c7360d9b01e9d0ee3c398e71c681d96a356ad0eb1d0738de1ad1b26f0da390f51e87387563ac361e3c363a7461b636c3639c4e9d16839c78e358e6c63c71b1b93078f0ec760e66c39c7386b0db1b61b1ce26d398ce40d69ac6ab31b36568d5980
  decide +kernel

theorem part_llllllrlrlrllllrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llllllrlrlrllllrrlll part_llllllrlrlrllllrrllr

theorem part_llllllrlrlrllllrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6336b46b66686d998e875a36cd035b8e1e2e71e0738f0d6cd83669b389cce47359b01ce8d8e71c6d360ec75a70763b41ce3c39a7380da9a6d99273a686b66874cb536996c8c1dc9c6d66cd0396ce1f0b9c706ce3b0e5cc9ad1e01ce36358d9b1a36c9b436666b26b4b91b30e59ac6cda86b2d4d80d9b4da1cc73b0e75839b1cd839c7386b506ad4e65a8d68c6b68d5ad0cdd1b1ba3661ab6686b588d46d9b0d9ad0f878738e7078e39c3666cd0396a6b46cd868da66b4d86768dc3c6e83669ce0d9a6cd1c1aad53306b4ccd366c666cc369969a9aa6b6358cd353540
  decide +kernel

theorem part_llllllrlrlrllllrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e3d8e0e6ec83d8e5b076c6ccd81e70f3581ce3a6cd8e364366c6da50e71d4d99b306cd39b33403d9c1ece06d731cda1b39c39d01ec760db399b4366cd8075a6b0eccd90f31d668366cce34d946b4e5686cd9a6cd0d66cad500
  decide +kernel

theorem part_llllllrlrlrllllrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llllllrlrlrllllrrlrl part_llllllrlrlrllllrrlrr

theorem part_llllllrlrlrllllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llllllrlrlrllllrrll part_llllllrlrlrllllrrlr

theorem part_llllllrlrlrllllrrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b368b536ac66a3c99b1b693360da6c6d35a1b335a6a1ad98d6c372e4e1b36983699ad3506d35a368e9a6d3461ad3a5a331b2e64d9732368d56cd3518e6d1723a961b64d9a36c734369a9b4d836cb64dc86cdb261b566ccd90d9cb64c1b4d4db1b035a6ad46ad51ad35a366c6b43683a969e94b46752365cc9d33991aad51b33635668d5a731ab3435a1b4da2dac46ad4cc1caccd4d696666a0d6b5296b49ad5a94cd6a46b530
  decide +kernel

theorem part_llllllrlrlrllllrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ceb46399e93c8769c6d9383ccf0db260ead361d6c06cea743b33476661d4ea0738e9d0c36c75a31ba743ad36c98766b5076c3b03674e876663b330ea75039c74e860e65b26c6cc763b0e70e9c63a7466c8d986ad363663a746c738c74e33646cc0d9ce8e4d961d738b4d0ece7169a0ed1da0e7a1b0eb34759a1b1b236cd1b6686c6c9ce2c1cd366b46ce1b2d0ece65a6875ab341da3c1ec3c39c1d668eacd0d8ea75186d9a36cd0d8e9d44e71681acd365668d99b1b2b340
  decide +kernel

theorem part_llllllrlrlrllllrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d9b61ec0d7c3c1f38e63c71ce03d673340f5a87b01bcc70ed39c6c3669876a730769a3b40ed92d1db25a1d38ea7500ecdb360798f6a178c3c786ced1c1e968eb439c753a00d66ccd8d99b0d6b4878f0e70f1c68da746c74e26ccd906cd96c9b36350e669ccc7334e64d96c80db3636738367386cda07b8d8d83e719a0f4783d1e86c3e3c39c3663a746c6e31b2d9079c69cc9ce3639c68d96e20756c3b607356a8e6ad95a835b07a746c6c9b2d1cc3738d8e7135a3983a9d43a9d561c0766cd873399b03d5a178c78b61ecb39c6c60f5b20ec78373334d968da1cd56a6d074e839d996873a86cd87558e6b0d806cd669b272d0e65a6cb4d0d6ce34d991aad969a80
  decide +kernel

theorem part_llllllrlrlrllllrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrllllrrrlrl part_llllllrlrlrllllrrrlrr

theorem part_llllllrlrlrllllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llllllrlrlrllllrrrll part_llllllrlrlrllllrrrlr
