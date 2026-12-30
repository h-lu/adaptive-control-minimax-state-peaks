module

public import PeakReview.Proofs.BoxHigh.Part213

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7876 leaves, numbered 1657149 through 1665024 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrrlllllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7c78366ec3b1b60dd874e60366ec3b1cc371cd81cdd0f1ce0da6b1acd1acd3580f8f81b8dc734738d81cf0e71b1b360f1cc7361acd8d9039e69a1d6366876368d9ac1cb34d6359a359a6b073363566359b0d99b1ad0d9a6c6b341b3358d9a3669b0d66c6c8d66c6cd1ab074d8d9a39a6b0d66c6c8d69b1b346ac359a6a6c6acc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cdf1e039cfc3c0378e76683c78e81be0e6ec0f8d1ce3561ccd8d59876366359b01cdd839b83ac6cd1b3361b358d9a0ec6d86d35874d8d9a1acd8d6359b01cdd1cd86e39a0e6e1cd86cd8d68d69b039b878d86cd363668734d6366c3669a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrrlllllllllrrl pass_llllrrrrrrllrrrlrllrrrlllllllllrrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllllllrl pass_llllrrrrrrllrrrlrllrrrlllllllllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrllllllllll pass_llllrrrrrrllrrrlrllrrrlllllllllr

theorem pass_llllrrrrrrllrrrlrllrrrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x73f0fc03f836ec078f0e77873701e6e1cd83c78734d6366c076373639b0373639a1e36365a00e76ec1cde601b9bcc1cdd03c7c1dc3733439ac6b343b1b346b3600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllllll pass_llllrrrrrrllrrrlrllrrrllllllllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c3f03e3c1b377079e0de3b1d0dd874d806f8f03e3c1b371cd1b36006cdf1e07c78366e39b0dc6c06f8f03e3c1cf0d9b1b34039cfc3c078e76c73601cdd874d86e39a0e6e873706d358d9a3669ac0e6e1e3986cd358d66c1cd8d68da6c359a6a0d9b36366c1e3639b0d669a873639a3658d9a6a6807c7c0dc6f8f03e3c1b8d9b1b20e7c687668e6680e7873e360ecd1e33560e75874d607c3b1b960dd87636839c6cb1cd35346acd3586cd358d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrllllllll pass_llllrrrrrrllrrrlrllrrrlllllllr

theorem pass_llllrrrrrrllrrrlrllrrrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c78366f3c0f3c1cf874d86e39a037c781f1e0d9b8d8d9b00366f8f03e3c1b371b46cd80df1e07c70dc6cd3501ce7e1e03c73b639a039b8e6c371b07370e6c3669ac6b36073639b0d66c6cd0e69b1b346cb06e366c6cd0e6c7346cb0e6c726ac6acd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf61d8dce7c703c73ac01bb83cf06f8763a1ba39b0039bcf01cdf1e01b9be3c0739f1c03e1f07c7839b36366c0d9b36366c1cd8e6c35a6a0f8f06e3669a86e3658e69a680f86f81f1e0d9b363660dc6cd351cd34d83cd1ccd587334d981cf8dc0ee39878e3560e7961d6366839b1cd1ab1b2d4d1ab33586b34d636680de39d60f876381bd839ba0f3473361b34d61d358d6681cdd0e6e0e9b31acd1b363583b1b46cd873636686cd358d66c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x79e0de3c79bcf01cdf1e003d876378e7c60f1ceb000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrrllllllrllrl pass_llllrrrrrrllrrrlrllrrrllllllrllrr

theorem pass_llllrrrrrrllrrrlrllrrrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrrllllllrlll pass_llllrrrrrrllrrrlrllrrrllllllrllr

theorem pass_llllrrrrrrllrrrlrllrrrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7c3e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrrllllllrll pass_llllrrrrrrllrrrlrllrrrllllllrlr

theorem pass_llllrrrrrrllrrrlrllrrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6f8f01cdf1e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrrllllllrl pass_llllrrrrrrllrrrlrllrrrllllllrr

theorem pass_llllrrrrrrllrrrlrllrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllll pass_llllrrrrrrllrrrlrllrrrllllllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cd8d68da6c35a6a359b1b31c3669a9a6c8d9a6a6c6acc6b360d5acd0d966a6ad3586359a6b1acd8751ab523666c6b46b4d86b34d46b36366361b34d4d3660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7379839ba0dcd34733586d34d986d366359a0ee1b58736359a1d8d9a3666c1ab34d63668d9a6b03b1b346ccd61cd636686b34d6359b06b3635a35a6c359a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f839bb03f0f06f0dc7347336078f0e66c6cd83c6d1b361acd35076c7360f1e1b363643c786cd351b34d4d80e778736079b1cd83c786d3636681d8dcd8e683736391e36356078e63c6c35a6c6cd0e69ac6cd86ad4366c6cc6ac6acd0d9b1b346ac6cb346accd603b1b9b1cd81b9b1cd0f1b46cb0770dccd0e6b1acd06cd8d9a3658d9a6a6c35669ac3659a6b1acd078f0d9a6a366c6cc6ac3669a9a6cc3669b1ab31acd83666c6cd1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllrllllllrl pass_llllrrrrrrllrrrlrllrrrlllllrllllllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllrlllllll pass_llllrrrrrrllrrrlrllrrrlllllrllllllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cf36390f34d1ccd83b1b586d3660e69a9b1ab31acd86ccd8d683c71ab1b2d346accd61b34d636686b34d6359b03669ac6b346b34d61acd8d9a1b34d8d668d960
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73c399b1b360f1b1b361b2d43669b346c6cb530f1c6cb46cd35361ab34d60d5a99a6b1acd8d60d9b1b26ac6acc6ccd1accd636686ab590
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f8f03e3c1b8dc7347336039f1e0771cd83c786cd3640e6e1cdc1cd8d9a3669b074d8d9a39a6b0d669b341cd8d6369b0d96a359a6c9b073639b0d669b2366c6cd1ab0d9a6a6c6b30366e39b0dc6d07370f1cc3669ac6b36078e639b0d66c6cd0e69b1b346cb073c399b1b3439b1cd86cd350e6c6cd1ab1b2cd06cd36359a36356a4d5968d9669ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrrlllllrlllllrlrl pass_llllrrrrrrllrrrlrllrrrlllllrlllllrlrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrlllllrll pass_llllrrrrrrllrrrlrllrrrlllllrlllllrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1dc378e7e1b603c78f3639a00e78f1e6c73603761dc372d01cddc0e6f303b639b078f0d9b1b341e3c3669a8d9b1b26ac1b9a723c71ab0e69b1acc03e3c1b3761d8dac1bb0ec73406cde61d8e686e8e6b039bb078e706d8d66359b0d99b1ad00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrrlllllrlllllrl pass_llllrrrrrrllrrrlrllrrrlllllrlllllrr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrrlllllrllllll pass_llllrrrrrrllrrrlrllrrrlllllrlllllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6f8f03e3c1b8d9b1b36039f1e07c6d0f1c6cb5039b87361b35359b0734d6369b0da8734d8d9a3563669a9873639a365a3669a9b0d59a6b0366ce68d9b073639b0d5a6cd078d8e6c3669a8d9b1b26b073c3669b239b1cd1ab0e69a9b1acc1ab52cd963599a9ad039e1b36366873639a3658734d9358d59a1e335635668d99b06accd4d9a3669ac1b34d4d366359a359b1ac3569b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6f8e0f8e1b669cd80de781f1e0e6ce68dc734039a6e1c6d49ad3668b91e378356b435a6cd1366c734d6871b5a20d6ad686d39b09cd8e6c368d6b446e6c6cda0db1cd86d439b1cd86ad359a1b3539a6b0e06ae56837398dc74d073639b8359acd41cdc39b8359ac6cd35839a6b47363586d41b371cd1b360e6e1cd86b4d8d6683c731cd86b363646cd8d9a35606d62ce5359a6cd19c9ab2c1b35369ac339356ad1639a6b1b361b51ad3526cb3350da0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrrlllllrllllrlll pass_llllrrrrrrllrrrlrllrrrlllllrllllrllr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x763737c780e6f8f800dcdf1f00f1cf8db007c37c0f8f06cd9b1b39a06cdc7346e39a0e73878e61ab4d66c07e1e0dc6e368d9b039e1ccd8d9a1cd8d9b0d9a6a00ee1bc73e36c078f1e69c8073c78f3639a06ec3b1b580e6ec1cdd81db1cd83c786cd350f1c6cb1b34d4d0dcb473361b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrrlllllrllllrll pass_llllrrrrrrllrrrlrllrrrlllllrllllrlr

theorem pass_llllrrrrrrllrrrlrllrrrlllllrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e6f8f01ce7c7803c7c1f1e0e78e68dc6c0d9b8da366c1cd8e6c359b1b340f8f06cd9b1b341b8d9a6a39b1c9ab00f86f81f1e0d9b363668371b3636473639a3560f8d8738d961e3356356681cf8f03e36878f0d9a6a0e769a1e58e66839b1cd86cd351b34d93586cb4d3661cd3534d98d6680
  decide +kernel
