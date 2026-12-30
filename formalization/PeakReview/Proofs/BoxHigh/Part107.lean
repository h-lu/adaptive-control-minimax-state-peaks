module

public import PeakReview.Proofs.BoxHigh.Part106

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7834 leaves, numbered 828564 through 836397 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cab59b3471c9b5a2d0cea4ea5366c6ce686b5a1ad68e1acd35672c368da478d8e78359a6cd583669b3586d43c726b8d1bc3b1b21ad3966b06b4d668d81cb336b19a6cb072cd36966cb0ea1ab59a3393a94da59b2c7336364d6c71c86ad686b5a3872cd36b199b2c3a8dac43ca8d72cd443ca8d6d4b3944
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6d2ce58d69acd1b1b26b5a38e43a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78db1b239d879b0e71c0d669b2ce583669cb3961b4371c726d633478f0dad0dac635a6cd86c6c86ad6686b4d668e0f9c1f1c3c71b681f30e9ae69b806cd8d8e4d6b471c8e66b686b68e1cd370dac36906e38e4db19a35ada1b63873370da3690d69cb360733669cd8369cd86d0e6c6e1ad36686b4d9a383b8f06e38d69b341e3366c7360d9b1cd86b5a036966cb1ad366c36364d6b471c83659cb1ad3668d8e4d6b471c86ad680e9669ad3966b0e364d5ad1720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllrlrllrl pass_llllrrrrrrllrlrrrrrlllrllllrlrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllllrlrlll pass_llllrrrrrrllrlrrrrrlllrllllrlrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x72ad9b61d46d689b659a2d0cea93a94
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllrlrll pass_llllrrrrrrllrlrrrrrlllrllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x72ce58d6b471c9b4cc35ad0dad1c356cb39619d23669cd86d61b4c6b4d9b0d8d91ce370d69b360d69b361b0d9b1b3986b35a1acd68e06b34d9672c1b34d9672c3686b35a38e4dac668e59ac734d961b5a1b58c6b4e59ac36364359acd0d69acd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1f8f03e3878cd9d8e47a37803e61d3cdd0dc039e1e1b358d9e341b358d9cd0d6b41b8ec6c8dd1d3c0d669b2cd960d9a6ace586d073371d31cdd80f1b1cdc1acd8d9b2c0e6ec1b876364d9c723a6b876366078e4d9c68e9e1d8d90d69cb35803c71b36366c1b3639b0dac1b3c68e6e0d69ace5835a6cd61b06b9b1cf039b1ce1ad366b039e86e1e393598dc763641cd3563674d0d69b3406d68e393696359a6cd61b586d31ad359a363640
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ccf31ae69cd81e6c73839b1b86b4d9a07ce3c0ee3878e366c73600f9c1dc7839e1b35a07e383e31ad9b1cd806cdc368d935a6cd1b1c8dc786b4d9a1ad3668d86cd8e6c35ad0d6b4700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrll pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f83e83b1b86e36c371879c366da0e66d39b06d36c3680f1d8e478ec3cdc1b8d81cb358dc669b2c0f386ce6e06b9b1ce68371b986b35a074ed8e703cdc37a06e3c366b1cd35601b4e6c36364d66b471c8e6c7361ad359a1acd68d86ce58f1c9acc35ad0dad1c06e36364d6b471c8e6e1acd686b68e1b36366c36b0dac60d69cb3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrl pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrllll pass_llllrrrrrrllrlrrrrrlllrllllrlrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cdd8370e69b2c74d4f1c8366cb1d33c721acd683a6b8770dc61bb0f31ad81cb358dc71a6d2c1cb358d99a6cb0dac0e66f0ec6b839bb01bc3a6b0e6ec0e59ac78e4d96073767039e835b46d26ce36364798e66c35b361ad8e03b1b2738e391e635c35ad1b381b34d9672c0359b3471c9b5a2d1b2ce58d71c9b8cd0d6b435ad1c359a6cb3961b46d20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d35cdd83703cf43706e3c3cc6b875b0db1c1bae0f31ccda00fc70798e67a376780e6e8039bb073d06b8e4dc668ec6cc6b63641e34d963b1a9ad8d90d69acd0798e66c35ad86b638376707c70f19b603659a9b38e3936d19a0d9672c6b8e3936c6687581b8e3761e70e6706f30e9ad6c03761e636707a37701b2ce58d71c9b638d037474ecdc0737981ccd6d0db470e69b86d1b48ecf06ce36878cd69cd835a7346c06b6c36c636786c6c8f3873361ccd69cd0d9b470359a6d2cd9600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrllll pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f983c3b8e1b8e366c6cd81ccd9d8d473780d9cd1cde06cd3672c074d73639e03cf4370738f0f1c9acd1b8ec6c803e3878cd9b1cd81ccd9cc737039b1cd86b4d9ac074f363703b8f06e38e66c6ce9a01b36366c36b436b18d69b3586d1b239b1b86cd366c1ad366c368734d8dc7636435a6b3435a6cd1b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlll pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7c6c73780e6c6f06b34d9ac0e71e1ab9a9b41ce4d4dc78d90f2a0ee3878e3678e46f0e9ac0733761d35c1cde700dd874d6c1cde606ccd3963b1b27338e40356ce51726a74d4f1c8de1d8d70356cb39435a72cd61c39669e8da4d71721c7520d9a6cd61d1b49ad668b91b3c68dc6c35a72cd60d69acd86c35672c76364d9c721ab5a1ad68e06e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7cc3a6b9b1cd80df38f00f1c6b4d9b06d39a361b3639b0eb0d6b446b9b1cd839b1cd86b35a0e6e1b86cd639a6c1b358d9b0dac035cda1ce361b6370d6b436b47079b1b8371e1ad683c786cd8d9b06cd366c36b01b2ce5359ad1c726d63340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlrl pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrll pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1fe780fe3803bf8780fcc07e60e3b8f81cf0d69b3607d0e3c726b31b8ec6c839a6c73b1c86b36681f18d9b398f1b035e8de0e6ec07a37839ba0d59cb1e3935c6800fe870798d7cdc3703b8e1b8e3a78763646ec3a6b600f9874d7379837000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrl pass_llllrrrrrrllrlrrrrrlllrllllrlrrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrlll pass_llllrrrrrrllrlrrrrrlllrllllrlrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ee0f3ec06e36c7371c80f9f01fcc1c399e3c35b61b8c3a76c1da6e0e786d0039f0734d9cb06cdb0da1cce58ec726e36390d69b34359ad1c1bd83f380dc726e33476c3718d9e1b1b20e72c7636366c6c86b4d6683cf06e361ce35ad0d6d1c1f18e66cda0d73639c1cd39c36b01b2ce58d66d1c726d63341b2ce58d6d1c726d4cc35ad00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7dcc6ec6e01f61e78371b607ce0f8c6b5a73600dd8db078e9e6c0738e4da66366d86cc6d39b0d8d901fb0f31adb037b3c00fa3e6c6e037cc06f71e03f303b4e706d370d8738f0d66b4359ad1c1dc70f1c6b3668399b3639b073639b0dad000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllrlrrlrl pass_llllrrrrrrllrlrrrrrlllrllllrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllllrlrrll pass_llllrrrrrrllrlrrrrrlllrllllrlrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f878e61f383b8f1dc39c0737835b39600de3b07c3b86ce6e01cce4e5366d86e31b4e6c38d903e1e39d07f83e3b00ef83d1d3b39c01f83f380f1c9cb1e6e0dc6d8366f06d9a1ad9ac30072e9394dc7b0ef06e36d01ab71d1d274b06cd4db1b2738e390ea1b34d9b9a1ae6c31ae6c33a90e8f52cc41cec37136c5c8e71b6399ce39078de30d5ad07c39c723b1b61b39b60e71b0355b6334e50d9a72cd961d40db5a2d340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrllllrlrrl pass_llllrrrrrrllrlrrrrrlllrllllrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllllrlrl pass_llllrrrrrrllrlrrrrrlllrllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllllrll pass_llllrrrrrrllrlrrrrrlllrllllrlr
