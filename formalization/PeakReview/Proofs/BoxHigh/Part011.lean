module

public import PeakReview.Proofs.BoxHigh.Part010

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7666 leaves, numbered 85184 through 92849 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8ff43c0f8c6b71d8d91e8de00f9c1dc3673760e6ec003ec3b1b9bb073700f70770d9cdc39bb001e39f1e03c7378de00de8dd839bb01cdd839e839a6cb1d8d9359c81cf4370ee1b31ad8d91d36c36b86b8c0ec6b1d8d91bb0f31cce06ad36966b01b39b87376039b8737074d70db1b23b1cda1cd636700e6e1cdc1cdcc36c6cd0ec7361cd3581cdcc36c6cd0e6d86d358399c726ac6ccd366800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e863e63b36c0ee63e1d306cdc35a6b340fc731cf01df0783f0786d3963b1a9cd003fa370dec03bd83c1f438f1b26b3474e3b1b203f1c1e635bb0e9ae0f1bb001fc383cc6b99e391f0ec6a03d1fa37837a00de1f41acd639c9b2c1b3963c726ac36a1d8d939a3787636435a72cd0d69cb3470733a6a78e46f0ec6a0dc78e47b0e9c1ad3659a83d86f0737606cb3963c726e2d06ad3963b1b26ccd0dac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrlrrrrllrrrl pass_llllrrrrrrllrlrlrlrrrrllrrrr

theorem pass_llllrrrrrrllrlrlrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrlrrrrllrrl pass_llllrrrrrrllrlrlrlrrrrllrrr

theorem pass_llllrrrrrrllrlrlrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrlrrrrllrl pass_llllrrrrrrllrlrlrlrrrrllrr

theorem pass_llllrrrrrrllrlrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrrrlll pass_llllrrrrrrllrlrlrlrrrrllr

theorem pass_llllrrrrrrllrlrlrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d668e3936a58da59cb1ad3668e3936a586d46d626b4e59a38d90d5ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab5a3393658e59a9ab5a334d961b1b526b359a3390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x72cd3659cb0da369359ab471c8d6c6c9ae33475c3718d9b46d21ad359a1ad39668e1b2cd635b1c726d2c36a36a435a72cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccec6cc6b63646ed0ece1ce380e78763647b0f31cce06b34da59cb03d9c1e6399b41e8dd9c06b8e393696399b46d26cd8e390738e39369635b61b626ce38e4359ad03f30e9adb039bce01e8dd6c0df30399c726b633475c35c6399b1b206f983c3b3c1b38d87335b435b461e6366b6835cd37073370da03b3873361b35b435b1874d6b60ecf06cf0da06cb358d6c71c9b4b00d669b4b3961b1b26ad68ce47338e4db168eb61ad8c6ce36364356ad0d66b3470e59a9ab68cd36586d1b520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrlrrrrlrlrrlll pass_llllrrrrrrllrlrlrlrrrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f3780ef60fcc0738e66b1d8e4d71c80fec1c1e635d3c3b86e23d874d6c00dc78f06b4e59ac1cd3672c361cd3658ec6c9b38e435ad0d5ad186f60fa0e726cb1d8d935c720f1c9b2c76358f1b21ab5a0e9ae1da3646ee0f31cb81cb34d9672c1cb34dc669b2c3680dc6d39b07370da1b639e390d5ad0d5ad1c1ccf19ad1d38ec6c83731e3b1c86b359a0f8770d987b0dd81cb3536669b2c1cb358d669b2c36a06cb358d66b3471c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrlrrrrlrlrrll pass_llllrrrrrrllrlrlrlrrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f0ec7360f7079b8371b36c03671c9b4b1ce36a36c4da6cd1c6c83c726cb47370dc639b86c6c86b359a0dc6cda1ce386e39b0dac36b1873f039ac78d3666836c739a1ad68399b8e474ec3ad86e306b4d966b06cd3659cb0d81cb34dac669b2c1cb358d6b4669b2c36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrrrrlrlrrl pass_llllrrrrrrllrlrlrlrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrlrrrrlrlrl pass_llllrrrrrrllrlrlrlrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrrrlrll pass_llllrrrrrrllrlrlrlrrrrlrlr

theorem pass_llllrrrrrrllrlrlrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdc366cd0d9cd1c39b1cd3961b51b52373c1f0ec73606b3963671c9b4b06cd63c726ccd0d6b06d8d9371c72367361b8e1cdc36a3690d69cb3435a72cd1c0e59a6d4b3960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e70ee378c0f8ec723c761e70d9c06e378ec0d9a72d39603f83ee01e78770d98763b83cdc1b8da01ee1e6c1dc6e60e6e1ad681d3b639e3903e3b1a8f47c06e37c0d669b39600f61dc366d81ee0f3f01b8da73601b8d8d935b4668e6e1ab5a1b39a386cd39a6cb0da36a4039b1cce71c86b5a1ab5a31acd3659cb0d8da47639c366d1b88f361b8d6d073e0da6cd60d9cd86c0e59a6d62d3960d966b1b633936586d0d9b471c9b58b473639ce435ad0d5ad18d669ab3961b1b21ab5a1acd668c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrlrrrrlrrl pass_llllrrrrrrllrlrlrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrrrlrl pass_llllrrrrrrllrlrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrrrll pass_llllrrrrrrllrlrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x73e3c0f8f078cd9b1b3039dc706e6366b036e1cd8736358e66c1ce358d9b0d66c6cc1b363663666a36669ac1cd8e63669a8d9a6a6ac35669ac0e786e36366c1cd8d9b0d66c6c86cd8e4d968d966c1b36668e5a6b0d69ac1acd8d98d5a35698d9a6a359a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c3e0ec6f46ec1cdc0739b87370378737074d63668e6c6b01dc3678e70f1cd03678e68e6c1cd8e6c39a6c6cd00e77b07c07c7c0e7873639a39c6c073f0dc0f8dc1ccd9b1b301cdd839b8371c9b2c76358d9a0f1c9b2c74d636686ad5a0e9ac7347363586b34d66c1acd359b0da0e6e1e398736358d9a6c1cd8d6399b0d669b341b363668d9a6a3666a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrlrrrrrllllll pass_llllrrrrrrllrlrlrlrrrrrlllllr

theorem pass_llllrrrrrrllrlrlrlrrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e3e0dec0d9672c78e4d99a0d9cb1e3936586b583b1b26ce391d358e6c1ad3966a1ad359a360f871d8d98da6a371cd074d63668dc734359a6b36078e639b0d9a6c6cd83669b1b346ad40d6b19a6cb1acd359ac36364d5a99a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x74fb0ec6b83d1bb00fa37660de06f983c36d1b49b338e474d70da6b00f7a1e07c78371b8e68dc6c03d8798e6707a39db01b2ce58e671c9b63341b2ce58d71c9b33435ac1ada36936671c8ecc6cd86b4d60d69b2cd60d69b2cd61b073d0dc3ac6b31ad351d35a366c0eb1b31ad351cd8e6c1acd359ac0dc7361b8d86cd358d66c1b34d6359b0d5a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrlrrrrrllllrll pass_llllrrrrrrllrlrlrlrrrrrllllrlr

theorem pass_llllrrrrrrllrlrlrlrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7d0e3be0fb01f0fa0d9cb1e39359a07d0cec6c9ae391cf0ee1b8c0ec69e391f0ec6cc1ad3966a07c70d9d38ec6c8f61d8d700d7b0e9ad83c6eb01ec3a760e6ec0d99a6cb1da364d9c6803cc766e6079e347c3b1ac0dc6e1ad359a073e3b1a3d1bc03e8f60de81bd83e839a6cb1d8d9359a01cd8e673435ac35ad18d69cb351b1b23c763647b0e9b81acd3659cb06b34d9672c361acd3658ec6c9acd0d5ad0d5ad180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrlrrrrrllllrl pass_llllrrrrrrllrlrlrlrrrrrllllrr

theorem pass_llllrrrrrrllrlrlrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrlrrrrrlllll pass_llllrrrrrrllrlrlrlrrrrrllllr

theorem pass_llllrrrrrrllrlrlrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1fde1f601fb070e67634d71a3a71cd01f30ec6f1b1cd800fec3b1b99a0f474da00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrlrrrrrllll pass_llllrrrrrrllrlrlrlrrrrrlllr

theorem pass_llllrrrrrrllrlrlrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ffd0f01f9807f307d80e7c1f1c366ed0ece1ce383e61d35b600d7cc3a6b69cc0f1ba07a39d9839e8399b46d26d3638e47663666c35a6b00ec6f1bb073701b9b873703c6f073639b0e6c6b001fd83f3c00fdc0df301f0f83b1ce6e1cd81b39b1cd839b1cd86cd8d9a079c36736366836734d1cccd5800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrrrrlll pass_llllrrrrrrllrlrlrlrrrrrllr
