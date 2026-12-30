module

public import PeakReview.Proofs.BoxHigh.Part122

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7716 leaves, numbered 953208 through 960923 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1cf3639a07c3c7580fc1f6079b1cd83c786d3636683c786cd351b36364d583cd3478cd587334d603ec1f41e6c723c71ab0e669ab30e9b31acd078f34d0f2c73343b1d1cd60d99a9a6b1acd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1f0f83f60e6e073c3b1b46cd61d3636681e3c3a6c6cd1cd3583747361b8da1b34d8d6681e6c7360f1e1cd358d9a0f1e1b363646cd8d9a356039de873701e6e1cd83c787363668e69b01cf3639b03cd8e6c1e3c3669a81ec3a6c371cd83599b1ad1ad360da6b1acd1b34d61acd8d90d9a6b1acd86cd351acd35360dc6c6cd86cd351acd8d9361b2cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e6fe60de80739e6e1cd803c7c1fb81f980dc763cd8e683cd8e478d8d583cc7586d8d660371e70f2d0eb1acd0ec6d1b3581ee0f31d83d874d839a69ab31acd1acd8d603b7439b81e3c3b1b1b361cd8d681e3c39b1ad1cd360dc7346cd86b3636600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrlrl pass_llllrrrrrrllrrllrlrlrrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrll pass_llllrrrrrrllrrllrlrlrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccd8d68d69b0d9a6a359b1b26c3669a9a6b0d9a6a69b31acd0d5a6b343565a6b1b34d870
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3e3c1b56a1b658e69a68763668d9a6b037c707c636ac1bb0ec6cc1cd39a2e4d658d666a6b40de61d8e686e8e6b06b3353668d9a6b06d3598d668d66c6b0d5a6cd03c7c1d358d9a39a6b06e39b0e71b435a6c6cd06e368e66c359a6a359b1b26ac0ea569ab4d61726d4b1acd8d933564d5a0dab51cd392734d3351b34d98d6686d5a1cad35a6b09ab4d6359a38da91acd358d66c3658d669a98d9666a1b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrllll pass_llllrrrrrrllrrllrlrlrrrrrrlrrlllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e37139e1723ae6873c278dc36a356cd10e3572b44d5ad16729b34d4cd935685c8ecd8d9a1b639a361cd8e4d8d5986d58d663666c1cad359a1ad352e4d58d669ac31acd358d69b0da8d5a6c90da8d5b52cd44
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cd9a6cd839b1cf1870f1e31ec3b1e06ae5686ce53726e2c2371d8ce6d23cf06e1b5ad0da736107b0f3870f9e07c7836d680d5a6da2ce507cf03cf0769b340fc781f1c36cb0367345a6d4b1cd8e68e35a93565a0ed4739a26e39b0e36a46d69b239b1cd1c39a69a6ac86d40d5b52b50d5ad16729b3694dc6d89b4e6c2e4336a4d5a6cb351684
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrllrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrlll pass_llllrrrrrrllrrllrlrlrrrrrrlrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f0fc0f370e6e078f0e9cc6b34734d6078f0e69ac6cd8371cd1b361acd35079b1cd83c786cd8d90f1e1b2c6cd35340e79b8736079b1cd83c78734d636681e3cd8e6c0f36391e38d581ba39b0dc6d0d9a6c6b343669ac6b361b34d435a6c6cd1ab1b2cd0d9b1b346ac6cb346accd80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x79cf3760e6e01e39e6c73600f87e079bcc1cdd03c787c70dab50dab1cb30ec6cd1b33580f1e1d8da399ac3a6b1b341bb0ec730dc7360d6669ad1ad3603cdc3c73078f839ac6cd1cd36078f0e69ac6cd0dc6c6cd86cd3500
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrll pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6fe0fb803f60fce01b8ec769cd079b1cd83c786d41dc3cd34372c6cd340377e30737601dbb073703c7876368da6b0e9b1b3403e1e3b607b0ee1e69cd01b8b394e785c9ab5a2c1e364e71723ada1cf09e370e356a438769cd83c7870f1e1b51ad36688f36391e363561cd3635660d5cad0da96729b3352d35611f3c0f8e1b6583761d8da0dc7346c6ad49ab3351accd636683734d46e39a361cd34d3661b4d66359a1ab4d66836c6b31acd86cd8d686b4d8d9a1acd358d66c3680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e3e0fe0fb806cf1e1db439e11d8eb683cd39b078f0e01b3b1da736079b1cd83c786ad41dc3cd8e683cd351e3935603d8763cd8e6c07b83ce1e69a81e3c38dad135a6cd1723c6c6ac6cd3526accd407f8e06dd80e7879e0f3636436cb51cd34d0f31b61b4d6039e1e636ac369acc3a6c6cd07cc3b1b43747360e59a6b1b346b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrll pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e6fc3ec01cdfcf01bf1c003c787c7e0366cd366c0d9ccdc8ec678dc41e398f61d8f03572b40fdc0df8f006e3b19b691e70dc36d61b4e6881b8f3c1da8769b3436736187c7836b4d436ac734d340f9e079e0eb6681f8e0f31b5606da2cda94e6c7271b26cb400
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrll pass_llllrrrrrrllrrllrlrlrrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6f37439b80f370e6c1e3c39b1ad1b4d80e79b1cd81e6c7343c786cd3503761d3586e39a1acd358d66c1b3358d9a3669ac359a6a1acd358d668d963669a9a1b36366c3658d669a9a35666b03c7874e6359a39b1ac1ba39b0dc734359a6b1acd06e39a366c359b1b23669b1acd1ab078f0d9b1b2366c6cd1b2c366c6c9a6acc1ad363668d58d964d599a35666c6b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1bcdf1c0e6ec03cdd839b81e3c3cc6d61cd35874d98d6680e79b878e6079b878d83c78734d6366c037c781f1c39b2d41bcc3b1b341cd39a2da935658d666a6cd06d5b239a7344e69a69ab2366c6b31acd0dab41cd58e59a3599b0d99b1ad0d5a6cd0d5a6b1acd8706e8e6b0e71b43669ac6b34359b1ac6b4d86cd350d69b1b346ac6cb340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f83cdf1c0e6eb01e3c3e3c1cd5b21b3669a8e6c726c1e68d9ab0d9a6b01e3c3cc6cd586cd359874d98d66837987639a1ba39ac1cb4d35359a359a6b01e6e1e39c0f1f074d98d668e69ac0f1e1cd8d6366c1b8e68e66c359a6c80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrrllrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlll pass_llllrrrrrrllrrllrlrlrrrrrrlrrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ada95a8b36a535a6c9726ac6ccd35871b526ad364b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e3e3c1d9b1b341b669a8e6c7346ac1e636ac369acc0fc781f1c36cd3507cc3b1b41cd8e6c3635a6a4d9666a39669ac6cd03f18798da1bb0e9b0734d34d98d668d669ac1b56399a68d666b0d9ac6cd0d69ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b3b1e1d6d0e784770eb9a0f36366c1e36c36a03e1d8eb681ee0ee1e69cd806e2ce539b85b526b3668b03d8763cd8e6c07cf03cf079a6c81e3c38d5ad13669b36172371cd86b4d46cd8d931b34d4d35079a7360f1e1c3c786ad686cd366c23cd8d9a1e36c359a86e39a3563659a0d5b2cd40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrllrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlll pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrllr
