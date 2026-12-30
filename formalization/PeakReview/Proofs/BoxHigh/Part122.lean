module

public import PeakReview.Proofs.BoxHigh.Part121

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7799 leaves, numbered 945409 through 953207 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78f0ec69b3691e78370e6d46d348378770d1bce0f8e1b3606b4da59ca0de781f1c39ab41bcc3b1b341ae68b3658e599a9ad06e35b44e69a5c8d9b1acc6b3436a0f1f0798d9b0d9a6b0e9b31acd06ec3b1b30e747360d65a6b1b34d6073a39ac39c734359a6b1acd0d66c6b1ad361ad35036a59ca6ab4d66c2e4d5960
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73b79c0e6f8e00f37c7039bb01e3c3cf06da86d69a8e6c7270798e6ac39a6cc03c79bb0739c079ba1e39c0f87c1d366359a39b1ac03d8770dc1bcf03e3c1b56a072b4d6d166ca1b93696371ada2734e4b90e1b6d0e7344dc73471b236ac734d31accd436b4395a6cb3511bcc3b1cd0dd1d35839a699b26ad1acd35839ab1cb31accd1b3358d686ad5a0d99ac6cd1b34d61acd3646b4d8d9a380
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrll pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7c3e0f8f06e35a6cd06f0d9b1d8cd720e78c7c3b8686d41e6ec1cde700f1e1cd35a3b872738da40f1e1e70dc36d46d3923cc73561cd35981bb83ce1cda8379876366836966a6b2d358039dc7360778737700f1e1b353c69ad01cf37839bb00f379c0e6ec078f83b86c9b38da4763668d9a6b0073639b438da935a6b3945a3676346ec3ce1b381ab95a1ab4d969b4b09ae4d696366c6b26b3438dab440
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrl pass_llllrrrrrrllrrllrlrlrrrrrlrrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrlrrrlll pass_llllrrrrrrllrrllrlrlrrrrrlrrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ee0ee1be1e3cdf1839cec01ec3b1bc73878e6003f1e07c7839bcf03cf06e6c6cd80df1e07c70d9b2c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrlrrrll pass_llllrrrrrrllrrllrlrlrrrrrlrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d8f8e79ba1e39c03d8763e3639b003f0f1e731cd80f61d8f34d01f60dbce03cdc3c7307c3c39b1ad1b4d81f0f0e69b1b34399b1b361b335079b1cd0f1b86cd350f1b1ab1b2cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78f37f06f7003c73cdf1e039bb000f37ee06de600f1cf37439b801f0fc0fd837cf0073c3b19e3711e7836d0db3646ce68c073c3b1d6d079a7343c6c707c70dcb436ac6b340f7079e0db4d906f8c3cc6d81cdc2e4d5a9639a69a6ac9acd01e6f3073740f1e1f18dab0db1acc3b1b31acd80f1e1d8e68e66c39ac6b41bb0e9ac371cd0d66c6b1acd800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrlrrrrll pass_llllrrrrrrllrrllrlrlrrrrrlrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrlrrrrl pass_llllrrrrrrllrrllrlrlrrrrrlrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrlrrrl pass_llllrrrrrrllrrllrlrlrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrlrrl pass_llllrrrrrrllrrllrlrlrrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrlrl pass_llllrrrrrrllrrllrlrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrll pass_llllrrrrrrllrrllrlrlrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f61d3878e683e86f074d6359a39a6a0f86d8734d635473635a364d6583cd31cd8d35472ccd43666c6b46b4d1b2c6b34d4d1aacd46ad23b1d1b361cd8d61b34d8d46b34d635936586b34cd35586cb335351aacd4d350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f878f363907b0ec740fb07d81e6c7343c786cd350f1c6ac6ccd4d0eb1cd346ccd603ec1f41e58e668d9a6b0e9ac6cd0763cb0e9b30e9b1b3435666b1ad1ad3603e8e9b0f1b41bc39b0d9ac6b46b4c1b8e68d9a698e69ac6a6a83c786cd351b363668d586cd3534d5987334d598d6686b36358d66c1b2cd358d9a3669ac3569a86b34d6359a3658d669a9a1acd358d64d5359668d5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ec3b1f61d8eb07b0e9c03dc1dc3e39a3903e1f607c6c7360f1e1b363643c786cb1b34d4d0f2d1ccd1b34d6073cd8e6c0f3639878e36583b1e58758d98399b1b346ac6ccd4d1ab33586accd635a078f34d0eb1b343b1d1cd836599ac6cd1b34d83c66c6acc6b346b34d61ad363641f43c3a6b1b34734d0ec71cd1cd3586b4d350e71b1b26a9acb340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrrllrl pass_llllrrrrrrllrrllrlrlrrrrrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrrlll pass_llllrrrrrrllrrllrlrlrrrrrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad668b365365a66a6ad0b6a4d5a6b3458d669ac6b346c6b4d49ab3350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x73cd8e6c0f3639a1e3c3666a0ec79a68758d9a0d9b1b346cb1b34d4d1ab33586accd636683c786cd8d91b363668d586cd3534d5987334d598d6686accd8d68d69b03c66ac6cb346ccd86ccd8d61b34d8d9a1acd358d668d99a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78f0ec6d1b361cd8d683761d361b8e686b34d6359b0371cd1b361ad3636686cd358d668d960f1e1b4d8d9a1b36366c36586cd8d9356356683669b1acd1ab1b34d4d1ab33586accd63668366b1b346cd361acd351ad363668d586cd3534d661acd3534d598d6686cb3535a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73c3b1e6c721e69a39a6c1e636b0da6cc0f70770f2c1f30ec6d078e3563669a98d599a8d666b1b340f98763686e8e6c1b34d6359a359a6b06d63598d99b0d9b1ad0d9a6c6cd03c7874d8d9a39a6b06e8e6c371b43669ac6b341b8e68d9b0d66c6c8d69b1b346ac0d9a6a66c9ab46b34d61d1ab5689acd364b646b3636635636598d99a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6fdc0dec03f60dba073c3cc7586d35987636366c039e6e1cdc079b87360f1e1cd8d6366c03d8770f34d07cc3b1b41e3c3669a8d9a6c9c365a69a8d9a69b31acd079b1cd0f1e1ab0f1b1ab1ab3436b1acd1accd835659a9b34d6079639a68d666b0d9ac6cd0d669ac6b343666c6b46b4d86ad41ba3a6c371cd0d669ac6b360d9ac6b46cd361acd350d9a6b1acd1b2c6cd35340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrllrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrllrl pass_llllrrrrrrllrrllrlrlrrrrrrlrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrrlrlll pass_llllrrrrrrllrrllrlrlrrrrrrlrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e3c39a6c6cd0d9b1b361b34d4366c6cd1ab1b2cd0f1c6ac6cb346accd835666b1b346cd360d669a9a6acc6b346b34d61ad363660d599b1ad1ad361b34d46b36364d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6d3598d668d9b1ac35a6c6cd0d669ac6b361b2c359b1b26ac6acc359b1b31ab1b2cd1b3360d5969ac6cd360d9a6a69ab26b346b34d61b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x79b1cd83c786cd350f1b1ab1b34d4d0ecb1b4d346b335835659a9acd358366c6c9c6ac9b2d1ab33635a1b50d599ac6cd1b34d61ab4d46b363668c369ac6cd1b34d61acd8d91ad363668d586b34d4d35660d66cb350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6cf3c1e6c736079b1b343c7361b2c1f1c3b34d436ac72cd03dc1de0f3639a07e383cc6d581e370d9a6c8d9b1b346c3669a9a6ac8e69c9b1ab31acd03e707c63ab07b0ec6c1b639a3563659a3666c3599ac6b41e69a8f1c9b0d9a69ac369b31acd0d669ac6b36039e1d8da366b0e6c6cd07b0e9b0dc734359b1ac6b4d81b8e6c371b435a6c6cd0d9a6b1acd86cb40e69b1b346c6ad49ab3351ab3358d9a1b51acd6689ad36359a336a46cd358d668d58d9a6a635666a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrl pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrlrll pass_llllrrrrrrllrrllrlrlrrrrrrlrlrlr
