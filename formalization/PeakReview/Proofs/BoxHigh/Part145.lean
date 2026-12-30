module

public import PeakReview.Proofs.BoxHigh.Part144

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7696 leaves, numbered 1123686 through 1131381 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ff60f807f1e00ff34d07d03e6c7343ab0ec72cc3ac71b3603d63a39ac39b1b341ec3b1c3d1ce0d666c6b46b4d80fc3c1e6c6b46d3581e69ac6cd83c6c7361b34d403f87c0f4d8d9a39a6b03cd8d68da6c1e398e6c359b1b20f8f0766c6cd07669a8e6c7346c07f1b1cd80fcd340f473878e61b34d6359a1cd8d68da6c3669a8734d63668d58d9a6a6873639b0d58d9a6a68d9666b00ff1c0fb01f8f07669a87658e69a68763a3a6b01f31d5874d661d38e683e87c1cb3358d9a359a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f0fc0f34d6366878d8e6c3669a873639a3563669a9a1d58e69a68e566a0e79b1cd81e6c7343c786ac1cf2c3ac6cc1b36364d356636668d599a6b039e69a1d4e66874e8da1ab335358d91e38d8d966356668d669b0d650
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1beb0e9b30f1cd03e39a3c6d07c3e0d669ac6b36039f1b4736079b1cd0f1e1b34d40eb1cb31accd1cd635a1acb646b34d6359b0d586b2d933661b4d8d9a3563669a9a35666a0fa1f06ccd6359a359a6b0763a39ac39c73435a6c6cd074e39a399b0d65b235a6c6b346ac1e3c359b1b2399b1b346ac366c6c9a6acc1acd3533564d68d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6fcd8e6c0f3639a1e3c365a83e69a1d6399a03f34e43cb473343d1d36607e60fa0f1c6ac6ccd4d1ab33586ccd635a037d1cd61e39a07c7347360f8786cd358d6680f336366c1e398e6c359a6a1cd8e6c3658d9a6a68765a8e6c7268e69a69ac1ab2d358d9a6b06d363668d58d964d599a35666b1ad0da86cb3358d9a359a6b0d5a6a35a6c6cd1c1d366359a39a6b0d669b235a6b1acd1ab0d66c6c9a6acc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c3f1d1ce0f8786b34d6359a0f1e1ce391ccd8d9b0d583ce39878f0d961e38d6365981fc3c0f8f0766c6cd03f1c1e63ab039c6d1ccd86cd351acd8d9a361b34d4d3661b34d4d3566359a07e3c0f8e1d960f61d8e839c731b1ab31b3361accd8d683b34d473639a3561cd34d35661d3598d6686b34d6359b01eb1ccd1b33587358d683d874e1e39c1acd358d69b03d1ce1e3986b4d8d668734d68da6c365a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ffc3c07f1e003fd83e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1be39a3c6d03e368e6c1e3c359b1b340e79b1cd079a68f1c6ac0e6b1ad1b4d86cd351acd8d9346cd3534d986cd3534d598d6683e1e1acd358d66c1ce39a399b0d9a6a1ccd8d9b0d58d669a9a1e3c3658d9a6a68d9666b06acb535a3669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78f83e6c7343c786ac3c71ab1b2cc3ac6cc6ccd607e383cc7560f61d383669a99ab26ad1acd3581ec3b1c3d1ce0d599b1ad1ad360e9acc6b34734d61acd3641e6b1ad1cd3583c73878d86b3636683c731cd86cd351b4d8d9a36037e69a1d6399a1e8e6b01f474d61e39a0fa1f06ccd635a3669ac073e39a39b03cd8e6c1e3c359a6a07658e69c98e5a66a3a6b1acd0d5ab43565a6b1ad361359a6b1acd1c6b4d48e69ac6cd86cb1acd35346cb33580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1fc780fe3c03c785b5a26b4d9b0b91e3c356b43669b361399b1b3471ad3520f3c1e1d5b343c7847c783ad36683b36366878db0d81ba95a0f8f07669b360799b1b343c786b4d41f1e0ecd350eac734d341ab568b394d596a6b41e3c3a8d69b344d9b1b25b2371cd1b1b2cc6accd0e0fcc1f41e3c3563669a9a36599ac3666b1acd07c70ecb0eac72d30ec7473583565a6b1ad360763a39ac3a71cd0d9a6b1acd0d666c6b46b4d86b4d40d56ad5a2ce50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1dad0e69cd84e6c78e9871ab66a23b34e66c1ce63c730ea1e398e6c3569b2369ac6cd10ea395a6b4da6c2e4da944da6b1cd3585b526ad352c6cd8d934d59359a16d5a23b3636473639a3561cd8e4d35661d8e598d666c1aad4d69b06cd353364d5a359a6b0e1b334d68d69b0d6a359a6c90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6fb4e683cd8e6c1e3e0da83e6c73607c6c7360f1e1b34d900fce63c6c0f8e639b07c3c369b1b340f9b1cd079b1c8f1c6ac07f1e03f8e03e1f06b4da6c1ccda399b0e1ccd8d9b0da8d669b2478f0d9a6a366c6c9a3669a9a6cc037e6c7341e69a3c71b07ac3a6cc07d61d8d9878e6c0fb07c1ccd3566359a359a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f3639b7103cf473c23db41da7360f1e1c07dc0fe3c0365729cf0b9356b4580df875b43c7847b4e683cd8e6878f0d807e69cd81e6c7360f1e1ab507cd343cb1ccd03f8f01f981e3c3a8d69b344d9b1b345b23c71ab1b2d4c6accd40356ce9459b529b6d1369cd85c8ed68734e6c273639b0e356a42dcad136b459ca6cb2d4d61720
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf0ece536c9ce2c1cd8f8770c387b0f3c1e0f9e07c783ab6680d5b5a2b943726b68b1e35cd139b1cd85b5211eda1cf09e3c38d5ad11e69cd83c78750f1e1ab646cd8d9b083dc1f1e0ed41f8f03e3c1d9a6cd01cad35a6cd166d4a0fc781f1e0ecd8d9a07e3c0f8e1d9606cd399b0ba93569b258d9b1b346c6ac9b3341d69b3439b1cd84f1b1cd86d46cd3648ecd351cd8e68d58734d34d59836ad00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7ff9b1cd80fcb007fa1f000ffc780fcc00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7f379a683c73a03e39d60f1ce07cb1ccd1b33587358d6680fc74e1e3981f1cc78d83cd358d9b003f8e70f1ce03e39c3c73079b1ad1b4d80fc6c736079b1cd83b34d4078f83d366359a39a6b07a39c3c730d9a6b1acd078e639b0d66c6c8e69ac6cd1ab0766c6cd0e6c7361ab0e6c7346c6cb300
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7cd8e6c1e3c359a6c878f0d96a366c6c9a1e69a3c668e669b303f1e07c70ecd3507cc3b1d06cd8d9a3563669a935666a35666b1ad03f18798e87b0e9c1b34d4d358d668d669ac1d58e69a68d666b0e6b1b3435a6c6b340
  decide +kernel
