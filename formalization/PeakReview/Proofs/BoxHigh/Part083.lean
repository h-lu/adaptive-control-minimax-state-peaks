module

public import PeakReview.Proofs.BoxHigh.Part082

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7421 leaves, numbered 643236 through 650656 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1fcdcf00fc3b873703d87635b3601f83ec0f1a6ce347370d9c399b1b203dd8db078e7601f4736c1bd03e1f06e6366c366c6b43b1ad1acd800
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7b83cfc06e3673c7203e7c07ec1f40f871e3c35b1b30e9b61b63668039f06b67286cdb0e86cf1c9e2d0e3a91bc760f1d8f380dc726e38d1b36c371c366d86d1b20e6b1d8cd9b1c86b4d66c0d9cdc1b8d8738d5ac35a706f1c366b4366b1b36072cd359a9b1c9b38d072ce58d671c9acd0dad00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f9bc7301e73c3c720d9f0f1ce06b9726a07ec3ce1b36d03e707731b8399cd366c00f70ecf1ce03b61b8d6c83a7c71b81dc78399b3366807b0ec6cdc6e03d876373039e1ad9ac1b4e6c3a1cb668e3a91ccd9b1b360e6c7346b4d60e69b1ab46acd800
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1fc3ce1b36d03dc1dc6f1e039c6d3672c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7c8e6e660e6e83c66cd8e6c1b3639a3669b30734e36668d59b0766399ac35b1b340d6cd8e61b34d36668733358d9b076366c35a6b06cd35356359b0d9a6b0d9b1ac6cd80ec6cd86d8d61ba39b06b38d98d9a359b1b341b34d6366c366c6b0d9b1ac6ccd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ccdc36a356c9c399b0d6cb986cd398d6a1ace3660d69a6d33635a0da99c9ad1ab3636636686d69a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f1b86e0f1e8786e58e6674359a39b61cd603c6734d8f1b06e368f1b0d65ad3603a6bc6e1ce079c70dc67336366c035c6c9ad1d35c39a1b5a686ab6669ac386ad64e3a91ba39c39e0d9b1ac736358359b1b34734d86b4d359b0369a6cd86b646cb668d80f331acd86b63661ce8e6c1acb9353669b1b341b38d358d669b3436b341b34d8e69b0db2355b347078dc370d9b1ac73360d9a6c6cd86b363668366c6cd1b34d986cd353560754b34d99b1b361b6686ad6386b4ce40
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllllll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1fcc1c3e8677a1c3e19d6366c35a6b0dc736035b8e6c39b078e6c39c366c6b1ccd80e9b9b1e07c63c66cd8e68035d37363c0ec733683d1ceb01f38e0f31ad9683d1bb039c786cb66c1b36366c356c86ae4e36986b9a68e669ab0d9b1b3403a6f473ac1cf01e7870f1c74d6c369b0dc73600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f1838fa39b99c0de81e3dc60f835b8d8e781e8dc39c35a69cd8da06e3356cc3666cd86d41e635b8e68e6e037363c1ce38d96cd007c33b1ae1b361bb0e6b03a6b5cc1e3661bc8e6d81b4ce635a366d1ab938733601f18d6f8c3a6b9b1b03c6e80dcdc37073743c3ac73361ace61cda3a6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7d1f3d0e07d037e307c1e6ec1cf40e6f06e1b3963b1a9ae39039e1c798d9c36c6cc3761d36074d636c6a3747360e59ac6b34d603e31ccdc7361cdc06e6e1e0e71e1cd358d9b003e19e6396ec3a6c39b80dcdc3c1cf0f0e6c6b1b36037c61d35cd8d8074d6e370e703738e1b8cd9b1b3603e61d373303747361ce1acd3668e6c6b06cd36639a6c35a6cd81cd36366c366c6cd0d9b1b31ad35078cd9b1cd8366c7346cd350e69a6ad1ab3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6ba78770dc707b0f31ada03e1d8d987b0e9ad81cb358d9c69b2c0f9874d6cd81cf41ce368d9369cc6c6c8db4e1b3361ad8d9c07336364d69c723b31ace1ad8d60d9a6cb3580f37983706f43c3b1b26cd8d91d35b0e9b01e33a6b61d3586e37039b47361e361acd3668d9b1ac03659cb1b8e3936c6686b5a1ad68e1accd9672c38e91adb0db18d99b1b23a6b61d8d60e59ac6ccd3560d669b2cd61b58366c69b346b3636686b4d66c1ad359b0d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7cc3c9af67079396b4e701e8de600dee303e871e6399b435ad86d3638376707c6399ada01d35b0d6cd86b6383e70798e66da03659cb1b38d8e4d6d1c7206ece0f31ccdcc0f46ecc0d78675274a6b9a73839a738750d671ad48371c6d686d631ab9b0ce46b9a6c369b1b4399ab46ace06ada5a7281af46f38e073c0f46ecc1cf06b66c35b1c3666d46d30f31cb61b636680e719e4d6ac36b1b383761cd81d35b0ec6cd0dd1ce0d66c6c9acd1ad36366c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7dcc6f8077b81f40fb07878e4d99a3a6b1da36407e383e31ccdd8798e66c1e8dd9c003dc1f870e66d8e78e407a3a7e1d35c1cf60073f03669b3960da6d86d0f19b2c74d63b1b21ad359a1ad3668d8399cd3c68f87635073398f1d350d69acd07b0f31ae0e6ec0d9672c6b63935c71c83659cb1e39366686b5a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7fe8e9da0de807e403f20
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7e61d3ef43c0f8c78cdd70763661ba39d600f91cf3c3801bfa1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d2cd371d1b626d8b4733c6c9ac6eb0e6b03a7a1e8e47b30e9ada06ab6671d49a83c6d1ce1ab69a1acce69ac381bcb3166872adb169a78cd5b435b470d699c8751e5989d52c386ab5a99c9ad0e3a90
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1db837c1b9a837c1b69a8739a6b4383ee0ee1b36d80f473ec39b0de007de39b803ef60e03b706dc3a86f1cd0ea8dad3447dc1dc367507cc3a6e580f1d8db07a3d81b38e4ec58d6d86d386b363640f4787c1ace4d63c6cc6cd06d68d9c399a3a6b46cd8357334d007d83e835b61b63a86ccd1d9c3c66cb660d71b4c0ed86e35cd3606cda36987c635cd8d8f1b0372e61ccf0da81d92d34da69b361b51ab598e1ccd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f6e03fb0e6e0dec00dc6d86d8e86dc38ea4733c6e87a36c47cd8dc0ecc78cd5b203db0770dc741fc383cc6b99a78d806d8b935371e1ab9a686d34de1cd0ea1b2e68e3a903d87361e8f81cb34d71b31b341b38e9358dac72e386ccd836b3500
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrlr
