module

public import PeakReview.Proofs.BoxHigh.Part168

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7701 leaves, numbered 1309320 through 1317020 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1fcd8e681f580fc6c7360f1e1b363643c786cd351b36364d0f34d1e38d87334d980f9b1c8f1c6ac3c669ab30ec6cc6ccd07e30f31d0f61d383669a9a6b1acd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7f30ec743d1ce073c3b1cb31b33473635a078f0e6b1b34734d60f1cd86e3686b4d8d9a07c731cd83c786d3636683c786cd351b363668d580fe87c07e1e0f38e68e66c07e3c0f8f0766c6c81eb0e9b30dc7343566a6b360d99a9ad1acd35870d669ac6b361ab1acd352366c6cd86cb51acd364d1b2d4d3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff383e38760f61d8e01fd1ce1e3600f9e31ee0f31e0371ae53726b2c0dc6db44da69723a6b26b341f0eb1cc8f474d60dab40fb0e9c3c7381e3c39a9ab4734d6078f0e69ac6d360dc7346cd86b34d900
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ffd874e1e3980fcd8e6c007fcd341f400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7ffcd8e681f5803fc39b001ff363907c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7d87361ec39b03ec1f606ccd5a98d68d99ab531ad03c786b2d64738d8e71b0d5a83bb0e6c39d1cd81f60f83666acc6b46ccd8d681e3c3596b2399b1ccd86ac0d69a6b4d16ad49a9ad34d69a3356a635a0f38756a1cd69879c3ab50e6b306b4d35a68734e68cd96c98d68e69cd19b2d4c6b4356c86b4d35a4cd5a91e63b0e6cc3a71cd0d69a6b343599ac6b46cd3586cb50d696b266ad4c1d69a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d7360f1e1d439e1d46ad9b08f8e639b07c3c369a6cd078f0d96a366c6cd183d4a8d96cda172754a7336366c363569a936596a135a969a9ab5334d617548f36391e38d5878cd35661d8d98d99b06ad358d69b06cd3534d6359a359a6b0da86b34d635a6c363596c90bca956b34d668b9356513956cb4d14e6c6b46d361b34d46b36364d1b34d4d3661b34d4d3598d6686acd4d66c1ab33535a3669ac386b34d8d66c3365a90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1df1cc73607c6c7360f1e1b363641bcd8e683cd3478e35603f8f01f981f0f0e69ac6cd0e71b46cd86cd350e66c6cd1ab1b34d4d0f1e1b2c6cd35346cb33580fe307d81e3c3669a8d9b1b26c3669a99b30e669ab31acd07c70ecd350eac734d343b1d1cd60d599ac6b46cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7f1e03f8f00f1f0734d639a6b06e39a39c7343596b21b34d9a3365b261f0f839a6b1b4d83a71cd1ccd86b2d90d9a6cd19b2d9303f0f81ec71cd1d38e681e66c73360f1cc78e61acb5907e1e0f38da366c0f336366878d8e6c365a81b334d636669ac38d65ac935a3669ac6b346c6cb531b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7fe381f600ff0f803c7c1d66cd0e6c736139cc78d8751ad366c23b36366873639b0da873639a356365a981bb4e6c0f3639b078f0d5ad0379b1cd079b1c8f1c6ac0dad15ca6cd364b935606f3639b03ae4738c39e69a1d63998365b25c9a9ab33535a0f1e1b2d46cd8d9a386cb5336478cd3566359a1d507c3e83ab1cd34d1accd61cd6366839d61d8d9878e39b06ccd35a35a6c0f1d1cd61ce39a1ad36359a1b33635a35a6c3669a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7fc781f1e0ecd399b01f8f03e3c1d9a6c807e7076387ce0ec703c7c1d96c8e6c73618d699a3b2d4734e4c6b4cd01fe30f31d0f61d380fb0e9c3c7381f60f83a6cc6b34734d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1fc3e03f0f079c6d1b3603f1e07c70ecd3503d1cd61b8e686b4d8d6686ccd8d68d69b0d96a1ad36359a3365a986cd8d9a3563669a9a35666b03d38e68e66c1ce70f1cc3669ac6b341e398e6c359b1b239a6b1b346ac1d9b1b30e6c7361ab0e6c7346c6acc1acd8d934d598d668d99b1ad03b34d9a1e3639b0d5a872e4cd5a9875639a69a3599ac1ad34d69a1b34d93356635a3666c6b4365b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d9a6cd0f1e1ab50d99ab530ecd36687363c6c356a1cb93356a60d56b4d0da69b4d19acb5926b46d34da68cd65ac98d684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ef07a87a8dc47c783b34d9a0ead47339a303eb9a06f9a73406f0ba93a94e6c7361d91b4d366c26ad4b40f86f06cb4d4d99a6b075a39c636668eb4738c6ccd0ea83f1e0ecd3643ab51cd3930f31d1d36607379a6839ba0e6c7346ac6cb5346accd1accd635a07370e73836669ac6b34d60eb1ccc6ccd1cd636686b2d903d4a956accd358d669ac2d56cd13650
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7f60fb00fc3e079c6d1ce3680fec1f601f87c0f38da39c6d00fa1cc7cb90ec7307951ba4e539d4734e689b2d09b4d35a68baa47cb90ec6cc3e5a1d8d98356a669ac6accd3583c786ad46cd3668c6ccd1e334d598d6686ab590d69b1ad3619acb5920
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ef03bc1fc6c78d81e69cd0f1e1ab506f8d8f1b03cd39a1e3c356a00fc781f1f03bcd8e683cd391e38d5837587636600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d7343c784f1e16ad9a23f0e63d873607d83ec0dd26a7335a4d681e3c365ac8e71b1ce361d40f54a8d5b3455e70f50e6c8f38756a1cd6983aa39b17526a734e68cd96c935a135a69ad345d484
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x75cd0f1e13c785ab6688fd0f468f9b1f83e181e6c7e0f18371ab79a274a01f9e03fe0fe3c0035d274a6f0d5b5b44d73450e6e46ed0eb9a1e3c2139b91bae683ad1ce2172af1e16ad9a26ad92881f9e03f8f00d749d29b8d5b4d0e6d1e39a139a7345ab6483cf07a87a8e73847e1f03e3368ec71cd03ccd8e66c1cd8f1cc355ac81e55b2d351503d5b939454a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7375cd03c73f43d1a3e6c78d81e69cd0e6ad400d73455f0f18fc781f1e0ead9a03ae68a8dc9ca756cd0f1e13c785ab726a21372729d5b343c784d96ad485d5b4d1520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdfc781f1e0eadb26a07cf5a0e6eb403b8e6c1e6cc6b4736635a003c78ff0e75a0f9e0763ad403e398f1cc1b9b31ad1cd98d680fe61d8e87a39c07c731e398371cd635a39a6b000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrllr
