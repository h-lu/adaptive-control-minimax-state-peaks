module

public import PeakReview.Proofs.BoxHigh.Part142

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7975 leaves, numbered 1108417 through 1116391 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c3d6398d68da687cc3a70f46c3599a6b1b21e3639a365369a6a61d539a698d5a0df9b1cd07968f1c61ea39a81f1b47343e1e1b334d63641bcd343a9ccc1d96a3c6c636668e6a9b0d65365a99a9ac6b26a8d655a8d9569a0de69a1d3586e361aab4d351e3354d9a6a635568d5a68d50f1e1b4b1b8d8d93546cacd435956a69a956a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ff0f03e31da69a83d874e03e8e639b078f0e9cb31ad1b20f9b1a1d4f1983e368e47c3c35a69a878cd536699874d63586aad34d4738da3668d94d669b1a98d55a35569a26ad2cb551b2b35360
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7d47351cd0fa1e1cccd95358d643c71b29ccd8d4c3a9ccc6ad0d655a9a6a3e31d9473951ccd86b2c7363934d958d63593546b2b351b2ad344d55a69a96ca8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6cd8d9a3636598d99b0d599b1ad0d669b34359a6b1acd86ac35a69b266ac8d69b1b269b2cc6ad0b59a6a5b26a6ad344d69a6535965aa9a2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d8ea8e6a3668d6536699aa9ac6b268d9568
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x78f0d65a8e69ac6d3468d5a99a3666aa6b0d658d65b266b1ac6b24
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f9b1c83eb03c6c7361b2d46cd8d9346cb533661cd34d3566359a0f3639a1e3c3669a878f0d58d9a6a68796399a3666b06accd635a3669ac0f2d1e38c6ccd1d366359a1ad2d646accd635a3669ac3560f86e1acd358d91cd6359a39a6c35946d34d4cd65435a69ac96ad49a9ab48
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f381f980fc783cd358d9a0ecb6473639a30f8c7561d8d6603d8e39a3a71b41f0f835a669ac6b34d80fc3c1e9c6d1b341d9a6a371c6a83c786cb647336366c31ab533478e3563669a98d56686b4b591acb64cd98d68d99a6b0d586b2d93351ab534d4cd654d60
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c39b0d69b1ac8e6c6b46d361b34c39a6b1b269b2b0e69a66ca9ac35569a6a359b1b269ab31ab46ad24
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7f307d03f18eac3b1acc3b1c73603d8e8e6b0e71cd07c37836669ad1ad3603f0f079c6d1b360799b1b239b1cd86ca0f1c6ac6cd35346accd61b3358d686b4d8d9a1acd358d69b0d586b4d8d64d5365a91b34d6359354d9a6635683eb07c1cd34d366359a359a6b0796399a3666b0e6b1b343669ac6b341d366359a39a6b0d66c6c8d9a6b1acd1ab073639b0d66c6c8e69ac6cd86ac366c6c9a6acc1acd364b64d53569a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e63a3a6cc3a71cd0d5a6b1acd83666a6b46cd3586d4359a6b1acd86ac6b34d4c399b1b361b2c6b34d4d1b2ccd60d5ab50d5a6cd1726cb1ab334d684d9666a6cd1b34d61d46ad36688d9a6a69ac6b346b34d61acd351ad36359a361acd364d35642
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d4ad4d969ac2e4dad14d69b1b345ab26aa8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f9683e839b1cd1ab1b2cc6accd86b3358d683cd391e38d5878cd35661d366366686b34d6359b03ac73346ccd61cd635a1ad363646b34d6359b0d960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c731cd83e1e1cd358d9b03c786cd8d9a1ccd8d9b0d583cd8e6878f0d961e38d58d9660d66c6c9a6acc6ccd1ab33635a0e71b473361b34d46b363668d86cd3534d5986cd3534d598d6686acd4d66c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7f474e1e3980fcd8e6c03f1c1e63ab07b0e9c1cd34d3564d668d669ac1d96399a3666b0e9ac6b34356a6b341d366359a39a6b0d66c6c8d9a6b1acd1ab078e63c6c359b1b3439a6b1b361ab0da6c6cd1b1b2cc0fcb43ac743d1ce07d83e0e9acc6b34734d681f43e0e6b1ad1b4d60e9c734738da1acd8d9a07c731cd83e1e1b4d8d9a0f1e1b34d46cd8d9a35606accd35a35a6c38d5a93669a972359a6a69ab26b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab56ab5167528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7f1cc73603f363903d874e1e3986ad35359b074d4d668e69ac3a8734d6366c356359a6c91e3639b0d9a6a366c6c9a3669a9a6b03e8e70f1cc1f0f8369ac6d3607c3c369b1b3439c6d1b361b34d41e6c7343c786cd350f1e1ab1b34d4d06ad359a2e4d94d599a9ad03cd8e6c1e3c3669b21e3c365a8d9b1b26879a68f19b0e669b306cb53353668d669ac1ccd8d9a3563669a9a35666b0d599ac6b43569b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f875b431ed390f34d1d80fcf01f981b3694db49acb40fe307d81ea369c939a696a3a6cc6b341f1c3b50eac7330ec747358356b3503eb0e9c3c7307d0f839a9b34734d607c3c39a6b1b360e71cd1ccd86b34d40dd4ad16729ab4d6359b0b6a4d5960ec678dc479c3c3b1b21d472b4e659aa2732e4d9636669ad0b6ad11d8e39ac39c6d0d5a6cd0d669ac6b361c35a6c6cd1b1b2c870
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7e6c73b4603fb43ac70f4738039b1cd85b526b4dc9b8b0b91f0ee18f9c1e63b0372b436729b64d9684f1ce2732d91d366359a1c6ad66a20ed39b078f0e1e3ee0356b943669e337211e78c7c3ac60fc1f606b4d9aa0fb07d06e4d658e6a6b41e633a6c8e9c73436a81b95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7d83e0f19a6ac9acd1b33635a0f31d874d9874e39a1ab4d66c0ec71cd8738da1acd8d9a1acd358d66c360f8786b4d8d9a1ccd8d9b0d961b363668d58d96a60da95a6acb4d60d666a6b46cd35871ab5a26b34d4b91acd364d3564d66870d69b1b346c6cb31ab3346accd635a1b5a1ab35359b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78fc0dcad0d9a6cd84f19b91dc33b51cf0871ab715ca23f3c07f1c06e2cda94f1e16d689ad364b907633c6da23cf078756a39b1c90ea1f1e0ed683b34d46d8e68e0f8c7561d3598356acd43673617526ad4b1cd34d35356843a8e569cad369cd166ca2cdab45139c59b529e370e36b44d9a6a5c85d49cad3566a2c734e4d3564d668d669ac36a355a9acd1359b1b25b216e5688
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ff0f01fc7803fa1f03d6363668e6c6b40f363668e69ac1e39c3c6c35a6c6cd03e3c1da6b1b341d9b1b239b1cd1ab00fe1e0f34d6366c0ed36366873639b0d960f8e1d96a1d58e69a681f9b1cd03eb03c731cd86b34d46d363668d586cd3534d5987363934d598d6680
  decide +kernel
