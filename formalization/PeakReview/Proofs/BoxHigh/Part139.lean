module

public import PeakReview.Proofs.BoxHigh.Part138

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7919 leaves, numbered 1077182 through 1085100 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ec71cd1ce3683e1e1acd358d66c0f8786b4d8d9a1cd358d9b0d960ecd8d9a1e3c365878d8d58d9660d66c6cd1b1ab26ccd1ab33635a0e6b1b34734d61acd351ad363668d586b34d4d35661b34d934d598d6686ad359a0da6c6cd1ab1b2cc6accd86accd8d686b4d8d91acd358d668d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f1b1cd839e1b3636683c786cd351cd8d9a360f34d1e38d587334d59835a6a5a6a9acd35839b1b361b1b34d49ab3351b2ccd63668750d9a6a69b31acd1acd3586ad3646b4d6359a23a6cc6b34734d61acd8d91acd358d66c3561acd8d93635660d5aad4395a6b4d85c9b529b34d4cd935684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1da364d96da23b4e6c1cf0e1e3c356b439a6cd8438e569ad68b3a944da7361726ad68b1b363668e3564d59685b523cd8e6878f0d5a878e3563669a9a1d6399a3666b072b4d69a1b36364b64d5a36669ad0c6accd635a35a6b0da8d669b34438
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b95a2b94d5a6a59aa6b34d617526ad364b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f3c1e1dad0e6d847c783ab6683b36399b073639b0da80fb4e681f9b1cd806d8b3a94e6c73616d49ad366c2e40fce639b01f9b1cd01b8e6c38d5b351369ac6d3616d48e6c7361ad351b4d8d9a26cd3534d59079b1cd8371b5a0de1ad366c1cda39b0e0f3639b078f0d9a6a1e3c3658d9a6a68356cb3503f1e0ecd8d9a0ecd351cd8e68d583e31d5874d6607e69c83e839b1cd86c6cd3649b2ccd4734d34d6359a07d60f839a69a6acc6b346b34d60f2d1e3347334d61d366359a1ad358d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6fe39c3c6c0f8e639b06cda6c6cd03e6c7341e69c8f1c6ac03f3639b03cd8e6873c36583e5a1d636681fc703ec0dc6cd351cd8e68d58734d4d35661e334d598d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ff1e07c783b34d41f30ec7407f1c1e63ab07b0e9c0dd9639a69a39666b0e6b1acd01fa3a70f1cc0f8e63c6c1b39a6b1b3600ff60f807f87806ecd8d9a1e36c3561b8e68d58d9661d58e5a68d666b03e6c7341e69a39c6ac1eb0e9b306cd352d93568d669ac0f961d63661e8e6b06accd8d68d69b07334d598d668d669ac359a6c839cd635a39a6b078e6c3c6d0d66c6cd078da39b0d9a6a35a6c6cd1b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bfb83cf0783f1e07c783ad366803f8f03e3c1d9a6cd80fc781f1c3b2d406ead9a1e3c278dc3a8d69b3447669b236c7346c39a7269ab300ff1c1f18eac1ec3b1c07e61d8e87a39c0e74d6636668e6c6b400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7ec3b1c3d1ce073a6b31acd1cd3581ce6c6b46d360f1cd1cd86b363641f1b1cd8371b4d8d9a0dc6cd351cd8e68d580fe87c07e1e0f38da399b01f8f03e3c1d9a6a07a3a6b0f1cd0d669ac6b343666b1ad1ad3586cd350d669ac6b361ab1b34d4d0e6c7361b2c6b34d4d1b2ccd603f1e07c783b3636681f8e0f31d5078da39b0d9a6a359b1b26c3669a9a6cc39a6a69ab31ab41e66c6cd83c786cd350f1e1ab1b34d4d0ecb1cd346b335835666b1ad1ad340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7f0f079c6d1b360799b1b3439b1cd86cd3507c783b34d43ab1cd34d03f3639a07e581cd8e6c359a6c8e69ac6cd1c366c6c9a6ac8e6c7346c6cb31ab33603f34d07d073639a3563669a9a35666b0d666b1b341e6c723c786ac3c71b1ab30eb1b31b3360d99a6b1ad3603d8e8e6b0e9c7341f43e0d666c6b46b4d81f0f0d9a6b1acd0e6b1ad1b4d86cd35035a6c6b3471ab526acb46accd4d6871ab5689acd359a2e91b34d6359a3563669a935666a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1fa39c3c6c0f8e639b07c3c369b1b340f9b1cd079b1c8f1c6ac0e6b1b34734d61ab51ad3636689acd35335646cd8d934d598d6683e1f0734d6369b0738e68e66c3569b21ccd8d9b0d96a359b1b26878f0d9a6a366c6c9a3669a9a6cc1b2b4d5a6b03c786cd3646cd8d9a3561b34d934d59878cd3566359a1ab4d6359b06cd3534d6359a359a6b0da83d61d8d9878e6c1b334d68d69b07334d598d668d669ac359b1b21b33635a35a6c3669a8d66c6c9a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7fc780fe3803fc703ec07e3c1d9b1b21d9a6a39b1c9a1e63b0e9b300fec1f01f87c0f4e39a399b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f8d8e6c0f3639b078f0d9a6a0f9a68796399a0da6b1b3619b526acb46cb33536683e1e1b34d9a1ccd8d9b0e1b363668d58d96478e356365a98d599ac1ab5683c786ac6cd35346cb33586ccd636686b35359a1ab334d68d69b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7ada0f34e6c1e3c3a83e6c73981e731e3983e1f06b5369b00e569ad366a2cda943c785b526b4d9a2d1e3e0dad0d9a6cd84e66d1ccd871ab56884f1f06b4d9a86cd8d9cd09b39a8e71cd0da8d95a9ad3611f0f0da6b1b3439c6d1b361ab50e66c6cd1ab1b34d4c1b951b568ae5359a6c9726cb08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ff1e03f8f003fe1f00fe3c01f8f81d9a6cda0799b473360db87361ab5681f1e0f336366c0ecd8d9a1cd8e6c35600ff8f01f601fcc1f40fc70ecb0eac72cc3b1d1cd600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7f8781f1e0f33636681f8f03e3876580de66d1b360f1cc7361ab4d90f1b1cd86cd351b363668d83b34d473639a3561cd34d356603766c6c8e6c7346ac39b1c9a6acc3ab1cb31accd81f3639a0f34d1e38d83d61d3660d9a6a69b31acd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f1e07c7e03ad366c07e3e80fd0f81f19b51cce6803da8da736139b1cf1871ab5a23b34d9b41cd8f874c387b0ec70f1ce0d5acd0dc9ab1cd35840f66e476339a83e1dc31ec3b1d06e5683e61d8e87a3a706cb3535a6b078d9365a39ac6b4383d38e68e66c1e8e70f1cc359a6b341e398e6c359a6c8da6b1b346ac07cd8f874c0fb0e9c3c73078f8369ab1cd3580fc731cd81f1b1cd83c786cd8d9036729b64d5a1726ad668b1cd35a369b0ea3569b24d9a6a5a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ecb4d4d69b0ba935152
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b2d64b64d4d65ac99b31ad0bad344
  decide +kernel
