module

public import PeakReview.Proofs.BoxHigh.Part202

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7601 leaves, numbered 1572309 through 1579909 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrlllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cddc0e73e3c037c36e078f0e71cd1ccd81e3c399b1b360dc6c6cd86b34d906e6c7360f1e1b363643c6c6ccd46cd353603b1b9b87360739b1cd836c7361b3636681e78367363668366cd351cd8e4d581b8e6c371b0d9a6c6cd0e69ac6b361b34d4359b1b26ac6acd0d9b1b346ac6cb346b33580f3c1b39b1cd06ce6c6c8e6c731ab07c6371b2c399b1acc1b363668d963669a9b0d59a6b0d59a6b1b341cd8e6c3669a8d9a6a6ac3659a6b0e59a6cc6b343666c6cd1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllllrlllrl pass_llllrrrrrrllrrrlrllrrlllllrlllrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrlllllrllll pass_llllrrrrrrllrrrlrllrrlllllrlllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78db6390dccd1ccd83b1b61b4d60e69a6ac6acd1acd86b363583c71ab1b2cd1ab33586ccd636686b34d6359b03669ac6cd1b34d86b363646cd363668d960
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73c366c6cd83c6c7361acd350e6c6cd1b2c6cd35343c71b2d1b34d4d86acd3583669a9b1ab31acd86b36358366c6c9ab1ab346ccd86b3358d9a1acd358d66c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1be3c0f8f06e371cd1b36039f1e07c6e0f1e1b363640f86dc1d366359a39b1ac1ce8e6c39c6b43669ac6b341ce3668e69b0d66c6c8d66c6cd1ab073639b0d9b1b30e69b1b346cb0d9a6a6c6acd0366e39b0dc7341cdc39cc366c6b1ad3607363c6c3669b1b3439a6b1b361b34d41cf0d9b1b3439b1b361b34d4366c6cc6ac6cb341acd358d66c3669a8d669b26ac3659a6b0d99a9a6cc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrllrlrl pass_llllrrrrrrllrrrlrllrrlllllrllrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrlllllrllrll pass_llllrrrrrrllrrrlrllrrlllllrllrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7c78366e3c6de1cd80dd876373639a00dc6ec3b1b9b1cd03770798d9ac0737c780f1cf30373639b078f0d9b1b341e370d9a6a3669a9ab0739a68d9c9ab0e59a6b00f8f81cf0ddc1e6366b06ec3a6cc078f0dd8763661ce8e6c0dc78da1ba39b06cd366359a359a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrlllllrllrl pass_llllrrrrrrllrrrlrllrrlllllrllrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrlllllrlll pass_llllrrrrrrllrrrlrllrrlllllrllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cf8f03e3c1cf0dc6c6cd80e6dc73606dc7343c786cd35039b873707363668e69b07363668e69ac359b1b341cd358d9b0d9a6a359a6a6b073639b0d9a6a366c6c9ab0d9669ac0dc6e39a371b078e70f1b0d9a6b1acd81e398d9b0d66c6c8d9b1b346ac1e3c366c6cc366c6cd1b2c3669a9b1ab306cd363668d58d69a98d59a6a35669ac6cd03c786cd8d9a1cd8d9a3666a1b36364d58d59a1e335635668d99b06cb34d63668d669ac1b34d4d8d598d66c359b1ac3669b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3c73b078e6c0e6f073741e63670d9a6a3a6b1acd039ba1cdc1d366359b0d9b1ac1d8da366c39b1ad0d9a6b1acd80dc6e8e6c371b41cdc3c730d9a6b1acd81ce639b0d66c6cd0e69b1b346cb039b1ac9accd46cd358d9a1ad686b4d6689ad363668e36a46cd358d668d99a8d9a6a6c35669ac0e6d86d8d987636366c1b2cd4d69ac1b2d358d669ac361acd358d66c356a3569b2473635a369b0d669b2359b1b31ab0d9a6a69b3072b4d966a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e6c78e780de1cdc1ad369b2c0de1cdd81e393658ec6c9b3350733c6c8f1b86d364356ad03678e760de1d36073760e6e0f1b26cb46d358d9a0737439b8369ac6cd1b34d60ec6c6cd87363586b34d6680d66b345a6d4b1b2d35636669ad0e36a4d5a6cd1720
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bb0ee1ce6ec1e39d80379e07c78366e39b0dc73600f1e1b363c69b3906ce68dc76390dac1bb0ee1b0de61d8d9a0e569b4b358359cb1b38d9365a1c1f0de0ec6e1b63591d8d9a3666c0dd8763661ce8e9ac1b2cd3569ac0e761d358738d9a1acd358d69b06ccd4d9a3669b0d5a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrlrllrrl pass_llllrrrrrrllrrrlrllrrlllllrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrlllllrlrllrl pass_llllrrrrrrllrrrlrllrrlllllrlrllrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrlllllrlrlll pass_llllrrrrrrllrrrlrllrrlllllrlrllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e783678e7c780f1cdf0db800d9e39f1bc037878dcd8e6c01cdd839bcf00f8f073c3761d8e686e8e6c073c3747358738e683c7386e39a1ccd8d68d9a6c06de1cd83c78738e68e69b03c7873358d9b06cd8d9b0d9a6a00f8f06e37876373639b01bb0ee1ce6c7201ce3761d8dcd8e606f383cc6cd603c73e381e39d81b9b1cd83c6e1b34d4371cd1b2c6ccd343672c734d346b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrlllllrlrll pass_llllrrrrrrllrrrlrllrrlllllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e6f3c0739f1e00f86de079e0e78e70f1cd03678e6366c1cdc39b0e69b1acd03e3c1b366c6cd81b8d9b1b239b1cd1ab00de1cdd81f1e0d9b8d8d9b0366cd8d9a1cd8e68d960f8e1ce3666a1ccd58d6681cf8dc0f8db078f0d9a6a0f1b9a686e58e66839b1cd86b363646cd8d98d586cd3534d98734d363566359b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3e0ec6e6ec1cdd806e6ec1cdc0f86f07636c39a6b0e9ac6cd01dc3739c3c73039e39c3c6c1cdc39b0e69ac6cd80379e079e0d9e39d0dc73601cf8f03e3c1b8dc7346cd8078f83b1b5a1b58d9a1d8da399ac0dd8798d9b073b0e9ac1ccce4d58d99a6b40dd874d98738e6c1b3363668d9a6c1b34d63668d669ac359a6cd0378737074d63668e69ac1ce39a39b1ac3669b1b341cd8d6369b0d669a8d66c6c9ab00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b9bc1cdd80f1e1cdbc39bb00dcde0e6ec078f0e66d8dc47636d0dac6cc03b1b9bb0737406e6ec1e39c0f86dc1d8e68d99b0e6b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrlrrlrl pass_llllrrrrrrllrrrlrllrrlllllrlrrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrlllllrlrrll pass_llllrrrrrrllrrrlrllrrlllllrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cde780f1cf8f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrlrrl pass_llllrrrrrrllrrrlrllrrlllllrlrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrlrl pass_llllrrrrrrllrrrlrllrrlllllrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrlllllrll pass_llllrrrrrrllrrrlrllrrlllllrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad36728b936b458e726ac7633c6c86d46ad5a26cb353671726d4b0e364368d6b44e59a6ae568b4da9619c8de1d70e711cee0f31b8d81ab4db167286cb394e66726b2c387336369369a672399b1acc6b3436b435a6acd4473b0ec6cd0f1b46cd83599a6b1acd358399b1b26b346b363586ad5a0d99b1ad1b34d86b34d91acd8d98d81ad36a59ca1b4b3535a6b345c9b2c386acd6359b0e36a4d66a5c8d9a6a6c6cc6b3436a356ad10
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3c39d8763661ce366c0dc78da1ba39b06cd358d9a359a6b03747361b8e686b36358d66c1b3635a3669b0d66c6c83e1b8736358da6c1b8e68e66c359b1b307336366c3669a8d9a6a6c0d666a6cd1b34d61ab5a1ab4d9a26cd35363646b36364d58d59a3666c0
  decide +kernel
