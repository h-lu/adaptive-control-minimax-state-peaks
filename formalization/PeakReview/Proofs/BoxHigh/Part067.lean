module

public import PeakReview.Proofs.BoxHigh.Part066

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7964 leaves, numbered 519240 through 527203 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cdd0f0f8e1ccd6b41ad9a7360e69ce1b41d3734d83b31ccd80f31ad9b41b9b1b0e71c6d41bb30e9ad81ab68ce4da96399c6c6c9b3340ddc61d35b078dd0738e3568d59c359a6b0d6c6cc6b360733563566c3669ac3a6b1b360e59ac6cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ec3a769b80e6f8e0399b46d26d39a38e4769b0d9b870dc786b5a1ad68c0d6d1b626cf0d8d91d9e0e71b0e66ada1acda381ad3966b03b8dc1b8f0d5ad078cd9a6cd8366c7361b50798d6cd8e6c0dcd8dc1ce3c35a6a06b5a334da58d9a7361b46d26b4d938e41ab5a33936a58e6c7386d46d626b4d4e364356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x798d7376780e6f300d7379839c1cf43c3e3873359b41cb66c7360e6c7361b581d35cd8dc0ee31e335a6a00ddc707935ba39d839e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x73d0f0f8e1ccde70798d9b4e681e8e79c6e0072dd874dcd8dc0737980e6ee3c073d06b9b1cd839b1b86d6839c6e1b34d9b06cd366c360ee3878cd9a6cd81ad9b1cd839b1ce1ad3660074dcde60dc0ee31e33a6e6c70798e66b06e8e7400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3790dc35e370e707370f0d9b1ac6cd81e3366c6cd0d9b1cd1b34d41d35b34d0f2c6b3603cf0e1b8ce69b1b3606b66c730e6c731b3350737330ec6b60734d6366c359b1b34366c6cc6ac3669a9ac6b3439a69ab1ab346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e33a6e6e86e07c6399cec3a6b0f1b806e8e79c700ddc61d35ba370e78078de6073c38ee31e3365a1ad58d66873b0e9ac0e9ad58758d6686ec3a6c1b2d36364d668d99b1b340dd874d873706cd363668d9a6b06b363668e69ac3669b1b36035e370e707363c3669ac6cd81e3366c6cd0d9b1cd1b33500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b2cd6359a6cc36b0dad13566cd1c7239a6c6cd86b4d91b34d4d86cb4d8d9836cb350d5a6cb35870e59a6b34d6871d48e69a6b1b346ccd86b4d636686b34d63669b06b34d63669b0d5ad06cd36359b0d96c8d9a6c9c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e339e661d8d6c1e8dc0dd874da1cdc1b3363668d66c366c6cd039b8786d358d9a39b1b074d8d9a399b0d9a6c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x74d6cd8e703ce386e3365a0de61d36c0d9b1cd86cb646cd353586ad33661b3358d668d99b039b1b86cd351b34d4d586acd8d986b63668d99b06ace3935a359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6e8ddc60e7835bb0e9ac3c6e06e8e70e783659ac734d6073c3c39b1b34734d839b1ac6cd86b34d9a07718f19cd36366c0d6cd8e61cd8d8d5a037370e707370f0e69ac734d81e339b1b1b360dc6c7361acd8d9a074d6cd8e60f38e1b335606b34d639a6b0d6b4356b46359a6cd1b46d48d9b1cd86cd351b34d4d86acd8d980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cf0e3e31ccd9a686b58d66c1cec3a6b03a6b9a68758d9b06ec3a6c1b34d358d668d99b0d9a6b1b340dd1cd873706ccd63668e6c6b06b4d63668e6c6b0d9a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x73cf0f03cc6b71b473603d1bb8c0e6e1b86d3539ac6d078d935a39d87360eb341b34e6c3a8d5acc46b71cd1cd83c6e1ce1b34d6366c0e71c6cb661b34d9a36a03719d35c39b237473606ec3b1ac3746e0d966a6b34d681b8dc39c35a69cd358366c6b4734d86d981b9b1b839c78734d8d9b0399b3639a1b3639a366681cab59a6b0ba93a94d9a6c6cd86b3661ad364e1b2d4e3640dcb8738e356c86ccd9874d72d0ec6cc1cb4d4d5a6731ad06cb668e356c98d9a39a66ac6b31b3360dad340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f18d6f8c3a6f1b86e039ba0373743c1cf0e3b8c78ce66c6cd81ad72399b1b073ccc3b1ad803771874d7a370e700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1be383e31ad9cd1cd80dd1bb8c0dc786b4d9b06b4d9b0d86cda36730d5ad0d66ad1c1ad9b1cd839b1ce1ab5a0e71e1b363661b3636636039c6cd366c1b34e6c361cd8e70d69b3435a6cd1c1b9b1b839c786b4d9a0f19b34d91b34d3606cb396359ad1c726cb0378d8dc1ce3c366c6cd81e3366c6cc366c731ab074d6ccd0eb1acd81acd8d9b0da8da93569c6c8d99a6c6cc6ccd81b363668da8d6a4d59b1b23969b1b346b360d69ab3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7c70e66b4e683673639b073639b0dad03a79b1b81e71b8371e1b34d9b00d66b471c9b58b1cd8e6c36a36b135a6cd871b20da73471c9ad68b4738dc36b435ad18d9a6cd86c6d21ab5a0e6c6e1ad366b06cd366c361e3539c8dc76364359ab435a72cd1c1e3399cd1b8e68367391b8e61acd6683747387386acd639a6c1ab358e69b0dac06cb394d66b46726d62c1b2ce58d69acd1c726d68b436a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e7a1b8371e1d35b4e60f363706e3c35ad03771e07c70e66cd39b003c66ee3703b8f078e3678e46f0e9a80de61d378dc37006f8e0f31ccd9d31cdc03d1cf38e0371e1b34d9b06cd8d9b0da1b3c723c73835a72cd0d69b3587072d9cd1cd839b1cdc1ad366a0e78786d358d9b0734d6366c35ad003e31ade61d35cd8e701cde406e6e86e0e78787718f19b36366835b34e61cd34d5839e587635a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1dc70f19d3cd8dc0ee3c1b8ce66c6ce680df1874dcd8dc00d6f8c3a6e6c6e039ba06e8ddc60e7835b8e68e6c1b8d8e70d66c6cd81ce38d9b1b34366c6cd1ab41dc63c66cd3435ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6b9bb8f01cde6039bcc1bc1dc78371c6ad683c71b36366c1b3639b0da83cc73366c73606b9b1cdc0e6c6f06b4d9ac00e7a1b87c70e66cf1c8f1ce0399bc39a39bb01cde0e6e8359a9d8d93671c80e9ae6ec1cf01e7870dc674d63a6c371cd007635cd8e6f00dcdd83781cf4370f1c9b2d1d34ec6c80ddc781f18d6e8e6c3c6c036731cde06b4d9a86b4d9cb0e1ce4dc58ec6c9ae3643ad0d5ad11cdd0dc39a6cb1d3539a0f1a6ac6ce686ad6839d1cd86e361acd4d9a6c1ab358d9a6c36a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cddc780e7a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d37379839c0f38e1e33a6f1bc86e07718f19cdce383e31ad583746e806e8e79e1c00de47373d0f00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrlr
