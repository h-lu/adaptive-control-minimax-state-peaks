module

public import PeakReview.Proofs.BoxHigh.Part158

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7677 leaves, numbered 1231912 through 1239588 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7ec1f03d8e8e6b0e71b340dd38d9a39a6b07a39c3c730d9a6b1acd03e3c1b9a6b1b21b6539b1c9aa0e669acc6b346b34d61acd8d91b34d6359a3561acd3533551acd3533553583d8763878e706b33635a35a6c1d366359a39a6b0d66c6c873635a369b0d9a6a359b1b26878d8e6c3669a8d9b1b268d9666a1b34d4d3663568d643c731cd86b34c6d36364d51b2b351cab49aca6cb4cd4d6364d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e39c3dc1d8e0dc99b1ac72e4cd8d60f2e478f0d86ccd1e5b23c786c366686b4d35a6839a6b1cd361b1acb5930f9876387a3a7072d336358d669ac1d58e668d99a39ac6b435a5ac8734d8e69a33596c98356a5a6a6ad4cd358365b266ad4c6b46cb64cd598d686ad46b4d35a68c6ccd1acd358d66c356a359a6c98d99a1d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cab569a8ab59b1b271ab26cb42ea4ea94d599a6b46b4d8751ab4d926cb52d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ee0f3c1e6c7340fc781f1c3b2c0e731e361acd8d9a1cd358d9b0d961b36366358d59873639a35636598d599b03e368e6c1e3c359b1b341e3c3669a8d9b1b26c1d9a6a3c71ab0e669ab306cd3534d598d668d669ac0f3636478e3561e33635661d8d98d99b06ccd8d68d69b06cd3534d98d668d669ac359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f61ce1ec39b03ec1f41ce5a635a39ac6b40f87c1b4d35a68738da39c6d0d5a83e39a39b07c3c3669ac6b341e3c359a6c8e66c6cd1ab035a69b34d19acb5926b46b34d93356635a0f31d5873661d8e39a1acd358d69b06cd358d9a359a6b0d65b21ad34d668cd96c98738da366c3669a8d66c6c9b0d9a6a66b06cab59a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e398e6c3569b2369ac6cd1c366c6c9b1ab239b1cd1b1ab31b3360dab436a59a9ab4d61359a6b1ad3616ad48d666c6b46b4d86cd351acd8d9386cd3534d90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f8781f1e0f33636681f8f03e3875603ec1f981e66d1b360e6c7361ab4d90e6c7361b34d46cd8d9343b34d4736398d8734d34d980fce07d81d9b1b239b1cd1ab0e6c7269ab30ec6b31b3360770f36390f3351ccd0f31d874d983669a9a6b1acd1acd3580fb0ec70f473607d83e0e9acc6b34734d607c3e0e6c6b46b4d83a71cd1ccd86b363640
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7e6c736036f3639a03e1f0734d68da6c1d38e68e66c356c8738da366c356a359a6c9878f0d9a6a366c6cd1b0d9a6a69b303b70e6c1b9a6b46d360739a6b1b343c6c7361b34d41e6c7360d9b34d4371ab1cd34d06b4d6359a2da93565a35666a6cd03cd8e6c1b3669b21b8d8e5c9879a68e66c399a6cc1ab5334d6359a6b073639a3563669a98d99a3599ac6cd0d56b20e6eb073707334d598d668d669ac1e58e668d99ac3a6b1acd0d9a6b1acd074d98d668e69ac359b1b23669ac6b346ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e39fc781f1c3b2d41f30ec7403e1d8fa39b0f1cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x739ac6b4734d60f1cc78da1acd8d9a0f1b47361b34d46b363668d60dc6cd351cd8e68d58734d34d5983669a9a6acc6b46b34d60e69ac6b361b2c6cd35346accd61b2ccd636686b4d4d6683669a99b31ad1acd3586ad46b4d359a30
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d34da68cd5a935a369a6b4d19ab531ad0ea355ad344
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x79c6d1ce36837873706b4d35a683c7361ab51b4b6930f336366c1cd8e6c3669a873639b0d58d9a6a60ea55ab2d350e6cc6b4734d61d46b34d6689ab52d1b363668d63566366684e669b1b334d85aad648ecb1cd34d1cb335874d6359a1b34d6359a1ab33635a35a6c365a86cd36359a3365a983ca8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f8f0765b487397261e6c7360e6d2d90e672e4c0fe1f01f1e0ecb641f8f03e3c1d96c81e363c6c3a8da69b4d1365a3c6c7361ab51b34d9a31b3340f61ce1ec39c1ad34d69a1cdc98d68e72e4c6b4355ac8379b1cd0dc6cb0e719cb30eb1b346ccd607e383cc7560f61d3839a69a6acc6b346b34d607b0e70f473835a69ad3439acc6b4734d61acb640e55b2d35156ccd358d69b0e3596c935a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7f8f01fc700fe1e0f38da399b03ccd8d9b078d8e6c3669a83e3c1d9a6a1d9639a69a03f1e0ecd8d90ecb51cd8e4d83cc7561d36607e3c0f8e1d9a6a0f98763a0e6c7346ac6cd35346accd61accd636680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f8f81e71b4738da0765b23c7361b07e1f03ce368e66c0ecb6473639b0d80f873e363c6c07b83bc1f1b1cd807c39b835a69ad3439cc6b4736635a1b2d90da5b499ab530e73878e61ad34d66873635a369b0d96a1b4b64cd5a980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7fc3ec01fec1f003f87d80f3e8e70f1cc0f8d8e6c1f0f0da69b340f1e6c736079b1cd0f1e1ab00f3cb90e6cc3b87968736606f9720e6eb03c786c6cb64c6cd1e38d8d598d9a03f983e81ee1e58758d98763a39ac07b1d1cd61d38e6839b8739c1b33635a35a6c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrlll pass_llllrrrrrrllrrllrrrlrrlrrllrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f1c3b2c3aa72cc3a71b43559a69a8e69a69ab31ab46ad346b28d569a666aa36566aa6c3594d9a6b1b269b2b1ac6b24d655a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cb4d3669b0baa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ab5a68ab5a69ad3466cb649ad0baa4ea535a69acd19b2d4c6b46cb3358d687646b4d35a6c26ad4b42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ea54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f1e0f38d8e71b03b2d91cd8e6c360f8f0799b1b360765b239b1cd86c0da5ad266ad4c6b46b2d93356635a0e6e1e39c1ad34d69a1cd98d68e6c6b4356a1b2d93356a61e398e6c359a6a369b1b346ac365a99b306b4d35a6835a66c6b1ad334d61ab51ad2d6930
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7c783b3639c6c0ecb6478f0d83e3c1e71b1ce360765b23c6e1b0356d255b4b693356a4d683e1f06ab5a6873368e6c6b426cb64b56a47c39e0d69a6b4d0e731ad1cd98d686ad4365b266ad4c1d50d99a6b1b4cd8d61d46ab5a688
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrlrlr
