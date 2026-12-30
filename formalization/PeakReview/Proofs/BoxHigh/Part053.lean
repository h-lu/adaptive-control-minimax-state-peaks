module

public import PeakReview.Proofs.BoxHigh.Part052

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7483 leaves, numbered 411050 through 418532 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1bb8e0f31ade61d36c1cdc03d1be30371e1d8d4d6c6c8dd8758d9c074e3b1b23761d8d7035a6cb39606ecc3a6b60f1b836671c9b2c6b4d4d9a0e671c9b2d1b4d4d9a1ab5a06b747361cdc0f46e1ce1acd358e69ac0e719cd8d6366c1cd8d8d9b0d66c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrlll pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8f0f31ae6c73606b9bc1cf40e6e1b86ce58f1a6d01bbc3c0ee3878cd9d8d91bb0e6c00e9e6c6e0771e0dc71b363678e406f8e0f31af1cc7370073639c359b3435a6cd1c366b1b39a1b586d688dc786cd8d9cd06cd8d9cd0dac1b8ec6a3d1b83569ab358359a6cd61b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrll pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7c70e66ce68f1b0399ba3a7839bb80737839bb035672c78e4d99a03a6e6f06f4079e86e0dc7876358d6c6d23761d9c399c00d9b1b3b1a86ad686b3568e1b2ce58f1c9b8b0da8dac4737839bb035672c78e4dc583672c78e4d5a1b583b86c9ccd8d91d35b0ecd86ce381ad3659cb06ad3659cb0d80e731cd86b4d9a1ad3668e1b3963c6c9ace436b436b461cf4370d9cb1cd4e68366ac6cf1c86d683a71d8d91bb0f31ae06b34d9672c1cb34d966cb0d81cb34dac59b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cddc780e6f3035cd8e70736370dac1b8f0d69b360d9a6cd86c1dc783c71ad366c0e66cd8e7306ce639b0d66ad00ee3c1b8f0d6b41e38d9a6cd83669cd86d0798e66cd39b035cd8e6c1cd8dc35a6cd01b5a2d3658d9a7361b1b26b4d9a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrlrl pass_llllrrrrrrllrlrlrrrrlllrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrlrll pass_llllrrrrrrllrlrlrrrrlllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6f1e0e71ce70dc73603c786e39b0dc6c1ce70dc6c366c6b1acd80de36c1e3c371b1b36078dc366c6c8d9b1b26ccd0371cd86e39b0736358d66c359b1ac1b4d6366c366c6b0d9a6b1acd81b36358d66c359b1b34359b1b31b3341b8d8d9b0d66c6cd0d66c6cc6ccd0d9a6a6ac6b340e6e1cd874d8d9a39a6b07363668e69b0d9a6c6cd81cd36366c359b1b30d9b1b26cb06cd8d9b0d66c6cc366c6c9b2c36666b1b341b34d6359b0d9b1b23669b26ac365a6c6cd0d99a6c6cd1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x770d9e37439b80d9cde0e6e07370e6e0e6d1b4d874d8d9a03cf06e39b86e39a073c371cd86e360e6c6cd8734d8d9b00f46f30739d81ad9b1cc39b1cc6cd350d99ab1ab360db1b361b34d606e6c70e71c6ccd0e5ab1acd0ec6cd86cd3583666a6b1b346b361b33636681d8e6c3669ac369ac6cd0d9a6b1b346cd360d99b1b346cd361b34d8d9a06e39b0dc7360da6b1b346cd3583a6b1b346cd361b34d8d9b03669ac6b361acd8d91b36364d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78e79e03c78de3c0378f073c3791cdccc1b8e6d8078f0dc78db06ec3b1cc0e73b06e39b06d8d9b0d9a6b0da6b1b3601cdc73703c786f0e9b0e71cd80f1b7073a366c39b1ac1b8e6c371b0d9b1ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrll pass_llllrrrrrrllrlrlrrrrlllrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cb4d8d9a359b0d99b1b343566b1b34d83566b1b34d86d43669b1b361ad3646b4d4d83669ac6b361b363661b363663561b335358d9a0da966cb1ab4e39359a0dac59b2c6acd8d9359a1b5a0d969b1b31acd1b33636686acd66c1acd359b0e0d9a6a6ac6b346cd361b34d636686ccd8d9a3669b06b363668d9a6c3569b341b34d8d9b0d9a6c8d9a6a6ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7370e6e0f8c73366686b58d66c1cdb0da6b03a6b658758d9a1ce8d9b06ccd358d9a359b0d99b1b340e761b4d61cd8d9a1b34d63668d9a6c1acd8d9a3669b0d9a6c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6bc6c6e0e6c786cd36366c0f19b363986cd8e6365a0e9ad99a1d6359b03669b1b361b363661b363663561b334d636686cd34d58d668d9a6c0d9b1b346cd351b34d4d586acd8d9a1cb363668d66c1ab36366359a359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cf43c3b31b361ad8d61cda39b03b1ad86d3586e39b06cd358d9b0d9b1ac0dc7361cd86b36358d99b06cd8d6366c359b1b340d78d8e70736370d66c6cd078cd9b1b23669a6ac0d66c6b1acd86b363661acd6359b06b358d66c36b06b363668d69a8d69a9b06cd36366c3669b23669a9ab0d59b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d378dd0dc0ee31e339d1cd878d80dd1cf38c0f46ec1ce1ad9b1cc39a69ab0d99ac6cd0ec6b46d3606e698e666ac366c6cd0e9ad1cd83566c6cd1acd86b3636681d368e6c371cc3666c6cd1b34d8359b1b346cd361b34d8d9b01cb71cd1cd8371cc7386cd36366c0e71c6cd8d9a1b36366366680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrllrl pass_llllrrrrrrllrlrlrrrrlllrlrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrlll pass_llllrrrrrrllrlrlrrrrlllrlrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78de60dc736c0d6cd8e70736370d9a6c86e38d99a3659b06e6366c3669ac0dce38738cd9a6a1b3563566c1d8d9b0d9a6b06cd353563566c3669ac3669ac6cd03b1b361b363586d8d6359b06b34d6366c366c6b06cd358d9a366c6b0d9a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b8ce9b47361b8e60e71cd878d86b36358d99b03c6c6e1b34d8d9b073363668d9a6a0dce386e33669b21b36668e59b0359b1b346cd361acd36686b363668d96a1b2d938d5986cd8d98d963566c3669ac0d9b1ac6b361acd8d9a1acd8d9a3666a1b34d4d58d66c1b34d4d58d59b0d9a6b06cd35363598e668d9a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b34d4d58d59c3669ac3669ac6cd83966a6cd3583966b1b34d86d0d9a6b1acd86b4d9a1ad36638366c6b1acd86b3636686b363668d6686cd35356359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6f8c3a6b9a683c6e839c66cd8d9a1b363668d9a6a1b34e4d58d59b06e5a359b0d9a6b0399b3639a1b3639a36668734cd58d66c1d6366c35a6b06cd35358d668d9a6c3669ac6cd03ac6cd86b4d61ce39b06cd358d9b0d9b1ac1b34d63668d9b1ac3669b1acd80dc674d639b0dc73073639b0f1b0d9b1ac6b36078d8e70d66c6cd0d66c6cd1b34d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrlrlrrlr
