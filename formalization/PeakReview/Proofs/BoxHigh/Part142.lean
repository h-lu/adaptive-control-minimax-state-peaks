module

public import PeakReview.Proofs.BoxHigh.Part141

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7697 leaves, numbered 1100720 through 1108416 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1bfe3f00fdc0fcc07c66e47633a6b203fb07c07e87c0f638e6c39c6d003fe60fa03f0f81ec71cd1d38e680fe1e07e1e0f336366c01f9c3c3ab1cb48ec7473581f583e0d7259aa6cb4d681f0f83599a9ad1ad360e9b31acd1cd8d686ab6681e71cd1ccd83e1e1ad3636683c786b34d46d363668d5803fe1e07c783b3636681f8e0f8c75601fc781f1c3b2d41f30ec740dd9a6c8f1cd1ab0db1c9a6acc3a6b31b33400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fae6c0eb9b07a83f70770c7e3c0f8f075a6cd007dc1dc31f8fb803e3e07669d8cda00edc4dc53b34ec66db441e3f40f2a1e3e0eb92a372729d68f1c4d96c8400fae6c0eb9b07a83f70770c7e3c0f38756a01f61cc7b0e703b64d4e6cc6b401fc7e00ff60fb003d46b9b09ae6c2ea476e26e29d9a73360f1e1d50e719b2d920f5cd075cd0c7e398f1cc0f3639b06d96c81da6a734d617549a83d68731eb439b075a686d724d68d9cb931ad080
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b36536e273c2e42ea4d5ab5a2cea514ead6873c278f0e35a6cd11d9b1e336e20f1f81b50fb681f9a73601cad39e1726d68b0734d723ada1c9cea369cd10e06d4752b4d6a6d3585c9ab695a2c26cd8f469adb442dca93695a6d39b0b9356cad4585c8ed39b06e1cd5ad0e69cdc8479b1e398366ad9a8366d358da6c1ce68e6c36a06e5686b68b3a94e6c73685b5689ab5359a2e42736c8f1cd0e395a6acd44d5a6b1acd85b523c6d1cd86b4d46b36364c6cd3534d438d5b2cd442dcad10
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7fcf01fc7800ffc780fe3800eb94dc9b8b073639db434387d0ed39a18f69cd81e6c739836d680d5b52b94366da29b8d6d139a73685d211ed473c278f0b6b447669b360f1e1c3c786ad46d358d9b083d6d079a7360dc1f3639b03cd8e6c1b35a6cd01cad356cd459b5283e6c78e607c731cd8366d358d9a07cd8e6c0f3639a1cf0d581b35369ac2e4d5a96366c6cd1c6ac9b2d07356cd0e6c736139b47361b51ab4d92371b34d473639a361cd34d35660da80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7e7631ee0f3c1e01f9e07c783b5a07e3c0f8fb01d9a78cda00f8dc4e785c8ead9a1e3c278f0ea35a6e4d5101fe3c0f8f075a6cd03f1f01f8783ccda366c00ff0f80fc3e07a6734733603f1e07c783b3636406ecd8e67341e3e0dab41f0f0d5a6b3439a6b46d361c1e66c6cd0f1e1b34d43c6d86ac6cd353400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6fb4e6c0f3639e3076b40f9b1cec607e1dc31f3c0f8f076b403b3653c6e273c2e400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7cf18f875cd0c0fb683ae6c1e0f9b1cd81e78c7c3b860eb4d9b2807f1e03f8fb003726b9a2c76a369cd84e6c73c616d6880
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x72b4e569cad3659a8b36b1459b95a28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7f61d3878e603f3639b00fb07c1cad35966a1b64e65c8e9b26b34276364d99a39b1ad0dad0d59a9acd846dc39b0d69b1b3439a6b1b4d86ac369b1b346ac6cb5303f0ec63d1d381cd9ca6d4d681b39a9ad1cd3583c735878da1ab6681f1cc7360dc6d358d9a0e786cd8d91cd8d9a35606d5a2ce5359a6c9726ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f8f0756cd0766c78cdc83c7e06d41fc1f40ecda3a67340f6339a8e71b41f0e6e0d56a6b3600fcd8e78c07f473878e601e3c2da935a6e4d961723c6f06d5a1b394da9ad09cd4d5a39a6b0e356b3440
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7c66dc479e0f0ed6873c20fc1f69cd01ab7167283f34e6c07e78c7b0f31e0073c2e4dad163c7871ab67289b937163c6e278cb642da9075b433751b4e688f3639b06da86d69b935960e6e473c6c87036a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c36da26d39a2e475639a693599a837875a3c711bac3b1b306d5a0de5a1d6399a1ba39ac1ab2cd4d69b078ccd593568d99a6b4383c7c1cd63668e69ac1b8e6c39c6d0d69b1b341ce39a399b0d669a8d69b1b346ac0e55ab52cd437166d4a732d935685d49aad668b1acd358d66c363569a936599a84
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f3639b03cf18f7079c3c073c35ca6e4d69603f87631ec3b1c07e61d8e87a39c0f1f078d64d968e6c6b40356ce5166d4a6dc4e71723b1cc9b3350b72b44d966a6b4d61720de1b5a1cd39b09cdc8d9da39c438d5b2b94478f0d9b4a6d935683678d91b8e6a1c3761d3661b8e686ad6686cb4d6359a6b08750
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3b6868f5b41e69cd836750372b4359ca72da4da734584e71ada2734e6e42ea46e35a6ce9439b1cf1b884e768e7847b683b4e6878f0e06d46cae539e1726ad4b0871ab72b457288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fdc0fe3c00ff1e03fdc0fe38007e3c1da875a6cd83c78707c7e03b34d9b03e33748f38676a369c907e0fad0356da2b9400ff8fb007fa1f001ff60f807f87803fcc1f603dc33c6b48ec71cd40f98e8e9b30e9c7341f437835969ac6cd3580fc3c1e71cd1ccd81e66c6cd839b1cd86b34d400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7cd8e6c1da875a6cdb450e6d1cf1c8479dc31ee0f3c1e03b394dd26d39a2c0f8d6d139a73617523ab66873639b09ce63d8763c0da8d69b93716107b43b4e686e23da736079b1cf183c786ad7280d5b52b9403f1e07c7d80ecd366e407f83ee00fe780fe3c01ee19e39c47c783b50eb4d9b078f0e006d39b0b936ad1639b647c3b6873c21c6adc59ca26cb936d1639e1c6b6689b34d9b90ba90b6a40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d9b91db433c6b9a20f8770c7ce0f8f076b406e95a0f781de0f507e3f00f8fcf007669dc33c7388074ab9a73685d49d7274a287a8dc4de17523ad366c1e3c3878fb680f2b43669b372108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ccd5ea39a736139a73617520e6dc47cd39b03cd39b078fb80ea07a950e6dc47cd39b03cd39b078fe03a81ea546e2af1fc0751b34f866dc426cd3e19b710bb8a908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel
