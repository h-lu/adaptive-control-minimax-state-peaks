module

public import PeakReview.Proofs.BoxHigh.Part224

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7883 leaves, numbered 1741938 through 1749820 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrrlrrrrrrrrrllrrlllrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fc0fc7d83d9803fc0f87b0798eb01fc1ec3cd60769a3b3343a9d00fe0f660f34766683b31d47307d8d987669a1d98ea1d3a3607a9d1d8d6c2ec6d11ce2e713665ac83d33a6c5ce235a6ab500ecd85d8da689b34d2d99a46b32d64d583fe03ec1ecd81ec6b0ecd3407c7cd83e36681ec6cc3b363583b331d601f9b07c6cc1e69a3acc1d63a8e60f9b1ac3b3343ac743a71b01eccd1d9874e86cd83d4e8d8d9b03b39968d66ac1d9ad1b3406cd8d98b69a6935996a8d5a9a0
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrlllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.r pass_llrrlrrrrrrrrrllrrlllrl pass_llrrlrrrrrrrrrllrrlllrr

theorem pass_llrrlrrrrrrrrrllrrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l pass_llrrlrrrrrrrrrllrrllll pass_llrrlrrrrrrrrrllrrlllr

theorem pass_llrrlrrrrrrrrrllrrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l pass_llrrlrrrrrrrrrllrrlll pass_llrrlrrrrrrrrrllrrllr

theorem pass_llrrlrrrrrrrrrllrrlrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e71ec33d8478b4d9a5b320f3a3d1788d69b32d640f6362d9b1a4d65aa356a6c1d99a5b3349aad46b303ab53635875a6c68758ea0d5a9b1a3d3a3c5e235a6ad41d9ad1acd5a076665b326ad46cc3acb54d8d981d69a68eccd0ea741ab3343b334766686cd8d9b0d366c6cd86876366c2ec6cd84d9b1a5b33486a7598eb0d9b1b361a6cd8d9b08ec6cd85d8d989b334b66690d0
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrlrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7d83f1b3d8603d8de274b990766bcd84798bb1b313665ac80ef84ec5e348d9a5b3326ad41f36176366c2734d2d99a46ccb5935607b0d65aa6c6cc3d86ab5363603a5cd26ab51ab30f70e7b0c766c2e6c6cd841dc7c38f361878d9b0d3b1b361a366c6cd85b36366207e19e6c31e3662e6c6cc46cd8d8b669a4d56a83e366c339b1b361366c6cc5b36348d99a5b3326ad40766c6cc5b3636626ccd2d6646ab54d83b363662d9b1a4d65aa356a6c0f61ab534d1ec366681accb593563660
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrlrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f07ce7807c73e18f45e36620f39f0c3cd8678d9b0c7363662d9b1b3100d9af11e62f1b13665ac83fc0fc78f401f1f0f43b1d40f8f87a0f34799874e80f8f0ecd8676366c343b1ad85d8db09b36362d9a6907b1d476366c33b1b3611d36c2e6c4d99a5b33201b3d84ecc5d8d623669a5b3349aad40
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrlrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.r pass_llrrlrrrrrrrrrllrrlrlrl pass_llrrlrrrrrrrrrllrrlrlrr

theorem pass_llrrlrrrrrrrrrllrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.l pass_llrrlrrrrrrrrrllrrlrll pass_llrrlrrrrrrrrrllrrlrlr

theorem pass_llrrlrrrrrrrrrllrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.r pass_llrrlrrrrrrrrrllrrlrl pass_llrrlrrrrrrrrrllrrlrr

theorem pass_llrrlrrrrrrrrrllrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l pass_llrrlrrrrrrrrrllrrll pass_llrrlrrrrrrrrrllrrlr

theorem pass_llrrlrrrrrrrrrllrrrllll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7f07cd81f1b343cd8d981d9b1a3b3343a9d03ec6cd83d8d683b3634766683acc75874e03d99a3acc3a74366c1eb1d1b1b3603d336366c1d9b1b360766c6cc3b363580d66696b326ab51acc3ec6c3cd83acc7583a9d1b07cc71d3a1ccd81e99b1b360ecd8d9b01d9b1b360ecd8d983b34d1d99a06b2d4d8d60
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrlllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ff1ad83d8da01fcd879c00fce07d81f387c1d663ac1d3a360f38ea74399b00ecda19d8da6b426cda35a68b69ad1b311ad36362d599a4d65aa0fe703f301f60fb03cce6366c1d9b1b3601b368e5a6ac2da72d1ab5344d69b1b16accd235996b26ac0
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.l pass_llrrlrrrrrrrrrllrrrllll pass_llrrlrrrrrrrrrllrrrlllr

theorem pass_llrrlrrrrrrrrrllrrrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f39ec303e39ec31d9b42ec6d35a103ff60f66c00fc3ec1ecd81ec6b0ecd8d01fd83d9b01ec6cd0ecd8d983b334759801cd9ec30ecda176369ac26cda3662da6c6907f81fec1ecd800fec6cd83d8d9a01fd8d87a6807ec1ecd81ec6cd0ecd8d981d9b1a3b3343a9d03ec6cd83b363660ecd34766683acc751d300e7b0c766d0bb1b4d846cda35a68b69ad1b313599a5acc80
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l pass_llrrlrrrrrrrrrllrrrlll pass_llrrlrrrrrrrrrllrrrllr

theorem pass_llrrlrrrrrrrrrllrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.l pass_llrrlrrrrrrrrrllrrrll pass_llrrlrrrrrrrrrllrrrlr

theorem pass_llrrlrrrrrrrrrllrrrrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7fc3d803e39e1ce81f3d0798eb0e980f3c39d0e9d1b07cd1d9a1d4e873360766b46cd683b36366c03b3617636627334b66691acb54d83fc1f36079a3ccd01fe0f9b01f1b30f363660eccd1d9807e1f3079a3b30753a8d83f1ac3cd343ac750e9d1b01eb31d61d386cd83d4e8d8d9b03b36366c1d9b1b3406cd8d98b69b1b135996b2356a6c0
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ffc1f6007cf60f1d980fe1f303cd61e6c68758ea00e73d861d9b0bb1b4d84d9b1ac5b363483ff83e6c007f87c03f380fe0f6c0f8d9879b1ac0eccd1d661d4e81f8db079b07669a3b3341d98ea3a601cf618ecda176369ac2366d1ad345b4d68d989accd2d6640
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l.l pass_llrrlrrrrrrrrrllrrrrlll pass_llrrlrrrrrrrrrllrrrrllr

theorem pass_llrrlrrrrrrrrrllrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f03d9af6107f83fe0f9800ec73d863b36176366880
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.l pass_llrrlrrrrrrrrrllrrrrll pass_llrrlrrrrrrrrrllrrrrlr

theorem pass_llrrlrrrrrrrrrllrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.r pass_llrrlrrrrrrrrrllrrrrl pass_llrrlrrrrrrrrrllrrrrr

theorem pass_llrrlrrrrrrrrrllrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.r pass_llrrlrrrrrrrrrllrrrl pass_llrrlrrrrrrrrrllrrrr

theorem pass_llrrlrrrrrrrrrllrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r pass_llrrlrrrrrrrrrllrrl pass_llrrlrrrrrrrrrllrrr

theorem pass_llrrlrrrrrrrrrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r pass_llrrlrrrrrrrrrllrl pass_llrrlrrrrrrrrrllrr

theorem pass_llrrlrrrrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l pass_llrrlrrrrrrrrrlll pass_llrrlrrrrrrrrrllr

theorem pass_llrrlrrrrrrrrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cda39726ad42da72e46cb54d613969ab1b3616ad4d8d9a2356a4
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7ce0eb1d61d8d9c2ec6cd8472b99355aa1a9d63a8ec6cd85d8d9b08e717389aad50d46cccb6669368e4b66696ccd26ad46cc46ccada664d83f87c0753a8ec6cd85d8d988e717389aad50d4ea7476362ec6c4732e64d56a868d99a5b3349ab51b316ccd2d999356a3662356a6696ad4cd26b40
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7f701ecd83dc366c0771b1b360f38d8d9b03b363661d9b1b301d8bc69355aa356a6c1f3c39d03e783c79874e80ee39c366c1f1d1b1b3603b36366c1d9b1b360766c6cc3b3636039a696ccd26ab51acc1d9b1b360ecd8d9b03ad363475a6c683acc7661d3a0d99a3b36366c1d9b1b36076668eccd0758eb0e61b3341d99a3b3343a9d0d9b0d4eccd1d99874e86cd86a366b46cd85b35a366c20
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7cfb03e61ec6cc06cda35a6c1fd80f66c1ec6cd81d9b1b30ecd8d980de272d91ab53606fc0f61f1b03ccc76661d3a0d69b1a3d9b07b1b360766c6c3b4d8d81d998eccc3a741ad34d076668eccd0ea750dc6c364eccd1d99a1d4ea1ccd86a366b46cc5b35a36620
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r pass_llrrlrrrrrrrrrlrrlrl pass_llrrlrrrrrrrrrlrrlrr

theorem pass_llrrlrrrrrrrrrlrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.l pass_llrrlrrrrrrrrrlrrll pass_llrrlrrrrrrrrrlrrlr

theorem pass_llrrlrrrrrrrrrlrrrllll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7e0f9b03e366d079b1ad3603b368d9875c9ad46cc1d99a3b330396c9ab46cc3e3672e9079b61e2f139a5b3481d9ae46b54d83e2f313996b2355a9b01e65b326ad46cc3b2d9358d983acc76606ab54d8d60ecd8d61d69b1b06ce70d9b0d6367386cd86a1d8d9b0d3b1b361a366c6cc5b3636621acc75a9b1a3ab4cd0d9cc6cd86a6cd8d9b0d43b1b361a76366c31b36362d9b1b10d60
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrrlllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7b3720ff07cda01d8de274b9903f83e6c0fc1e366c1f3839b1b4c06cd7235a9b07ec1ecdc80f6369ad079bc472e9356a07cc369ad1b30f61cb993568d980d7272d46ad4d80
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.l pass_llrrlrrrrrrrrrlrrrllll pass_llrrlrrrrrrrrrlrrrlllr

theorem pass_llrrlrrrrrrrrrlrrrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l pass_llrrlrrrrrrrrrlrrrlll pass_llrrlrrrrrrrrrlrrrllr

theorem pass_llrrlrrrrrrrrrlrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f607b360f9f3601d8da6b01df81e8f340d9b1b30f3ec07b360f63660eccd1d99a06d35a3660df07c38f361cc1e366c353b1b361a8d9b1b316cd8d9886ccd1f30f363660f1b361b31ce70d9b0d60ec6cd869d8d9b0d1b363662d9b1b310d9980
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l pass_llrrlrrrrrrrrrlrrrll pass_llrrlrrrrrrrrrlrrrlr
