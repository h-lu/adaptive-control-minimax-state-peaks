module

public import PeakReview.Proofs.BoxHigh.Part127

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7959 leaves, numbered 991847 through 999805 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6f1ce1e360f86d8734d6366c0db1cd86cd366873358d9a36583736366873639b0d99a873639a3563659a0d9a6c6b346ac6cb531b3346acd358d9a0e71b46cd86b34d46b363663561b34d4d3661b34d4d8d598d66c1b2cd4d9a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7c3b1e73878e60377079e0de3639b00f1e1d8dc369a8e9cc6b341bb0ec730dc7360d966a6b4d606e8e6b0e71cd0d9a6b1acd8359b1ac6b4d86b3507c3c39a6b1b360e71b473361acd364399b1b361b2d1b34d4d80f37439ce078f83b1c9b33473635a07c3e0e6b1b34734d60e71cd1ce361ad3636681bc731cd83e1b8734d8d9a0dc7361b363646cd8d9a35606cd4d5a359a6b0d8d5ab44d669b2672359b1b346ac6cb31accd40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlll pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e71b83c786ad9a0e71ab668734f1b0c3cdc39ce078f83b1cc6cd1d358d9a078f8369a6d34371b4738da1ab640ea55ad34e669ac2eb24d43669bc39a19b5c9a89b5a68a6ec39b30e71cd8365a6a6cd360d9a6a6cd1acd358750d69a6b3471ab6484
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78e79b1b80f1cf3760e6ec00f1c751ab66c26ae6c2ea473c366c763371b4839e31bc3b1a1b5a0df078d1bb0ec7306ad65a6a1ae4e94da6c9acd083cd8e6c1e3c356b41e3c356cd43669b3c687076e1cdd80f1e1b358f1a6b903c787634dc6c8ec731b33506f0ec730dd874d60d5a6acd4074ab5a6b3945c9d68a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrll pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cfc3ec03f0dbb8078f0f1e6c737601e71cdc0f1f06d3539cc6b40763739d0f1ce0378e70f1cc1f0db839ac6b4734d800e76ee0737c7801e6f8f01cdf1c03c7c1e78378e6366c0e6cd8d9b073639b0d669b20f8f06cd9b1b21b3669a8e69a6c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrlrrll pass_llllrrrrrrllrrllrlrrrrrlllrrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x78e3a8d5b3684d5cd85d48e678cdc8dd7307636607b83b1e83d1cf2d80e55cf0e356cd135a581e8e70e6e0d57334d0e6b26b1e366366860fa952a3aa55e8d6c4d6c5a3cd39b078f0ed341e3c3a8d96cd10ea355b34d9b42f2a4ea51355b2d35144
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1bcd39b03cd39c1e3c3a8377c1f98077c1f40e678cdd23a75cd075cd0f1e1c00ecd157363d874f40f8a8d5e8d784de17521357a3784de175217a9520f1e1d46b366e426b366e42f2a478e3c6a6e91e63ada0eb9b06e3c3a80ddc1de0d7507e383ce1d69cd8074ab9a6e1726ad68b03de0770f41f30ec79a73601d2adc78746ad9a26ad9a2c1aea35cd135cd168f34e730738df03ad06e3e83b93943669d337210ea07d4a950
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrll pass_llllrrrrrrllrrllrlrrrrrlllrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x76568
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6acd4dc9b8b0ce4d5cad163b46e273c33646da73439e1c3c6e1b5a1ad366886d46b4da967289ab668b4da96366c734d871b526b4d4b90e36a438
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b52ce5395a6b3668b4da961726ae568b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x73c39db41da7360f1e1c1e3cd39b03cd8e73078f8356b403d1e3b4e681ec3b1b9b1ce601ce2e4da963c7871b5a26cd366c2e40f61d8dce63c73806ee0f3c1bc7346cd8078f0d5ad0d69b361366c7339a1b1ad5a23e1f06cd4e69b073368e66c36a1ce36366c35a6a359a6c9c079b1cd83c786d43e1bc1ad366a1b36399b43837398f1b41bc39b0d69b36073639b0da6c6cd0e69ac6cd1ab40e569ab568b36580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x733c66e474e3b46e20f8770c7b0ec781ab966a0f9c1e63ada07a3c79a73601ad8b3658f1e1c6d49ad3668b9078da4d9b85c8eb686cf09e3c36a356b4436a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrrl pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrl pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrrlrlll pass_llllrrrrrrllrrllrlrrrrrlllrrrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bcd8dc0f38dec078e366a6cd80df87c07e1f0371d33c6c8e7875b439e100d9a73619b49acd9a8b47398e6c36b435a6ce513726e2c768dc4e7866c871b5a20f1e1ab5a1ad366c26cd8e78c3635ab4473366c733720e6c73a61b50f874c7c3c7681ad3659ca1b394e726e2c381ab95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrrlrll pass_llllrrrrrrllrrllrlrrrrrlllrrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e70ed0ed39a1cd370c3a769cd079b1cd83c786d680e569b5a2ce50d6c59b2c6e3c38da935a6cd1721c371e1d46ad9a26cd399b90ba91e3c35a6d3560d9b1b39c870d9d8d91bb0f386b81ab95a1cad3566d2c21d46ab6b167288
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrrll pass_llllrrrrrrllrrllrlrrrrrlllrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6e4dc58ed1ce278e38da438dab44ea55b4e6c2e4dad161723b3c1cce1b356b4369cd847c78371acd9a0e786cd8f1a6b41cda371d8d0da81ad36a59ca1b68b394e69cd86726ad66a2c31cd8e78c368d5ad136729ae4d5866d23761d8d86e8e6c1cad359a86b3563669ac386cd35a35a6c36a3569b310da8d69b52ce510ea356d2cd44
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6b5a6cd839b1cd870e731cdc1ad5a1ad366cb08db37236763641cd8e6f03572b41cddc0e6f3c03659ca6ccda4d9cd1683c6c9ccb91dc364d9b1ada21b50356d4b350da96729b353726cb0b93572b4584
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrlll pass_llllrrrrrrllrrllrlrrrrrlllrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bc2e4ea53c71b51ab5a26cd39b0ba90ba93d9a8a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrll pass_llllrrrrrrllrrllrlrrrrrlllrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e39d9b603c73cd8e6e00e671b49b4e68b91cf0d5ad0da6cd84d9b1b39a1c6d5a20eb61ce273c36a35ad11db1cd83c786d43c786b4d9a86cd8d9b4381ab95a0ed8e6c1e3c35a6cd41e3c369ac78e4d5a0d9ce46e39a86d41e6e1ce703c7c1b935639a6b03e1e1cd8d68da6c1ce39a399b0d669b206d62ce5359a9ad3585c9ab52c1b34d9b0cda4d69ab35168d9cd1ce39a1b5a1ab4d6689ad363668e36a4360
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ec3b1e0f1bada0395a6e2ce50d9b2c78d939e1721c3b686ce278f0e36b11e69b83c71c3c786ad686cd366c21b56872b4dad167288
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlllll pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ef60fa03f43e06e3cc768769cd0d9e1873b4e683cd8e6c1e3c36b400e7e1f601fb06ddc03c7878f3639b03cd8e7381e3e0d9ca6d3580ec6e73878e606f1cc78d83e1b61cd358d9b000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllll pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7c7c0d9bb383e3c1b8dad039f1b6076c73740f1e1b35369ac00dc73e36f00edd839bb01e3c3c66b91d8d366a039e6e873701e6e1ce703c7c1d363668e69ac01e39e6f0737403e1d8f39c3c7300e786b4d9ac1cd8d9cd0e1b3b1a3761d3983572b43569acd611e3c3c69ad1cd8d9a0de1d346e39a1ab568371cd8738da1acd8d9a1acd358d66c36a00
  decide +kernel
