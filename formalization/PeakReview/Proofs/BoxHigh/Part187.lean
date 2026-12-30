module

public import PeakReview.Proofs.BoxHigh.Part186

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7827 leaves, numbered 1448688 through 1456514 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e4f398e6e03cdc3706e38e69ac733603771e07c78366cd3640d9b91b8e686d61ab5689ab358da6c38da91e36370d669b30d9b1b3470d9a6a6c6acc0e786e1ad366b06cd399b0e1d339a366c356b435a6cd11cce66c6cd0d9b1cd86ad439b1cc6ac6acd06ad36966a0d9ccd8d9b06cd8e6c3669a873639a356365a9a1b8d96a39a69b0d669ac1ad352e4d58d669ad06b34d936364d99a3666b1b3436b40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrlrrrrlrl pass_llllrrrrrrllrrrlrllrllllrlrrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrlrrrrll pass_llllrrrrrrllrrrlrllrllllrlrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x79e0d9e3639b0366cd8d9a1cd8e68d9a6a0f8e1b8d9a6a1ccd58e59a0dc6c6cd86cd351acd8d93561b334d3661b34d4d8d98d66c0e6c7361b363661b363668d961b34d4d8d59a1cd34d58d59a359b06acd358d9a3669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cddc0e6f8f00fc3781e3c3747361ce39a078f0e71cd1cd358371cd1b361ad3636681b9b1cd83c78734d8d9a0f1b86cd3646cd8d935603b1b9b87360739b878d83787361cd358d9b01e783673639b036736366873639a36581e39c371cd0d66c6b1acd839b1ad1b34d86b363643669b1acd1b3351b34d4d8366c6cd86cd351b34d4d86acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrlrrrrrll pass_llllrrrrrrllrrrlrllrllllrlrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78f0e79876366873b0da6b0371e36c1bb0e9cc1b356359a3666c3666c6cd03761d8e61b8e6c1b34d63668d9a6b06d358d9a359a6b0d9a6c6cd03e1bc1d363668e69ac1b8e6c39c6c3669b1acd0738da39a6c359b1b2359b1b346ac0e69b1b31acd86b3635a1b34d6359b06b34d6359b0d5a86b363668d58d969a1b34d8d9a3658d9a6a6c35669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e36f0e6f00dcde0e6e81e3e0e6d86d35874d8d9b00ec6e6e1cdc0739b878e60db87361cd8d6366c039bcc1e39d81b6c723c71ab0e66c6b30dac6cd1b3360770e72d0d9ac6b343b1b346ccd60d9669ac6b346b363581d8d9b0d9a6b0e9ac6cd0d66c6b1ad360d99b1b346cd361acd8d981e39b0dc7343666c6cd1b34d83a6b1b346cd3586b3636683669ac6b361b34d46b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrlrrrrrrll pass_llllrrrrrrllrrrlrllrllllrlrrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cdd839ce836cd1ccd86cd3586d366359a0ec6d61cd8d9876366359b06acd358d9a3669ac0ec6cd1b3361cd8d9a1acd358d66c1acd8d6359b0d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x73771839bb035b363673073639b0d6b41cdc3c359a9b360da6b1b361b079b1b8371e1b34d90f1c6cb46cd353603ce37078e3669b3606b99b1b360d9b1cd86ad41d8db3639a0dcd347335606b4d9a8b936a58d9b1b31b1b26ccd03b1b66c7341b9a723c71ab0770e6b0d9b1acd06cd8d9a35635698d59a6a35669ac6cd07363c3669a8d9a6a6c35669ac369a6cc6b3439669acd80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrlll pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrllr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73bc3c0de3781e3c37c7079c366cb41cf30ec6cd00f1b78737806e6f073703c7873a369ac3a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrll pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b70e6ec0f8f06cdf1c1e4db8e639b01e39f1b006cf1cde3681bc3b1b96039bb0737981e6c783c786cd8d983c786cd351b34d4d836d34733561b34d9807c78371bc3b1b583761d8e680e786ec3b1cd0dd1cd60739d0f1cd836c6cc6b361acd8d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrllllrlrrl pass_llllrrrrrrllrrrlrllrllllrlrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllllrlrl pass_llllrrrrrrllrrrlrllrllllrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllllrll pass_llllrrrrrrllrrrlrllrllllrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ce6c7360e6c7361b34d439b1cd1b2c6cb4d0d9b2c7334d1acd3583669a9a6cc6b346b36358366c6c9ab1ab346ccd86ccd8d686cd358d66835666b1b346cd361acd8d91ad363668d583669ac6cd1b34d86b36351ad36364d586cb34d60d9a6c6cd1ab1b334c6accd1aacd4d60d66c6b1acd86cd351acd364d586cb34d61b2cd358d61b2cd4d643669a99aac6a6b266b4b30
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d35a68cd5b24d4d9a69b34d19acb64c6a3355ad24
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x74cf1b23761d8d60d5cad0d5a6cb351399726ac6cd358746d688f47387361acd6359b06cd358d9b0da86d363668d58d99a983572b4395a6ad4b365863566cd1726a6acd3536685d5a239b1cd86ccd46cd35361ab34d61b2cd366359a1ab358d69b06b33535a3669ac36a1b34d6359b0d5a8d9a6a703ca8e55ab5a2cd9613a956cb334d45d52359b1ac6b361b34d46b34d93561b2d34d986cd3534d98d6686cb358d9a6c1ab33535a3669ac36a1acd358d66c3a8d65a90ea8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d56cd345a4ab59a6c9c6ac9ad1b33635a1d51aad6689ab528
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ce39b0e71ac3669b1b34359a6b1acd86cd350d66c6cd1ab1b2cc366c6cd1ab1b2cd1ab3358365a66c6b1acd3583669a9b1ab31acd1acd8d686b4b590
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ec3b1b437474d60e669b31acd1acd8d60dac6cd1b3361ccd8d686cd358d66c0e66b1b346cd3586b363661ad363668d58371cd1ccd86b3636686cd363668d961acd35356356683669b1b346cb1b34d4d1ab33586acd358d9a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1dbb073740f1e1ceb0dac6cd0ec6d1b3603c7c1d8da366b0e9b1b341bb0e9ac39c7343666c6b46b4d80dcdc39cc1f0de0e6c6cd1cd3606f0e6c39a6b1b34399b1b361b34d40f31b3561ccd3661d8d98d66c1b33635a3669b06b34d63668d9a6b0d66c6cd06b34d6359b0d96a359a6c9ac1b36358d66c3669a8d66c6c9ab0d99a9a6cc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrlrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrlrrrrll pass_llllrrrrrrllrrrlrllrllllrrlrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cdc3c73839b1ac73398d60ec731ccd1b7239c70d99a1ad2d69a0e69a734d871acb5930dd8763986ec3a6cc1b336635a3666b1ad06e58e69a3599b0d9a6b1b3435a69acd07334d8d669ac363596b260d5a9696ad9334d60d699b1ac6cb5336635a1ab51ad34d69a26cb46ccd8d68d9a6c365b2359a6cd18da99a1d50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e54ab566a6b4d871b526b52c2ea4ea53669a9b1ab26b346ccd8d686ad5a1ab4d66c26b2d92e90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x78e7c6d80f8763734d0366cd8d9b073639b0d9a6c873639a3666a3669a9b06f0d9a6a39a69b0e59a6cc0f8f06f0d9b1b341e3c3669b239b1b31ab076c723c71ab0e66c6acc1b363668d58d9668d666b0d59a6b1b340db639a1e38d96878cd58d59a1b58d9a3666b06acd358d9a359a6b06cd3536366359b0d66c6b0d9a6c6b340
  decide +kernel
