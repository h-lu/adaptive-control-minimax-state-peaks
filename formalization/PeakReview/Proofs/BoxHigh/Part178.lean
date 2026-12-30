module

public import PeakReview.Proofs.BoxHigh.Part177

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7595 leaves, numbered 1379043 through 1386637 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bcc3b1b343761d35839a699b26b46b34d60d9ab1cb31accd1b3358d9a1ab5683666b1ad1acd3586ad91ad34d9a30e71cd1ccd86b3636686cd358d668d961acd8d9358d5983956acb4d43566a6b4d85c9ab529b34d4d364d6684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1dbb07379c03c786d358ec726ce36903c7879c398d9b51b4e48f346cd86cd36606ee0f8e1cda837987636683696729acb4d603cdd60f1ce078f83cd1b386cd351d366359a07c3e0ec6cc6b361cd8d683747358738e686b34d6359b00d5a6cb936961726ad5a2c7338d64d968d99b1ad0da8d5acd1359b1b3466c839e346ec3ce1ce06d5a1ab4d66d2c26b69369a5a366c6b26ccd0e36ad11bb0ec6cd0dd1cd60d966a6b4d60d99b26ad1acd35870d99b1ad1ad361acd46b34d9886d60
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrll pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d70d9c39c6b9a23e3c1b35a6cd41b8d9a78d35c839e31f0ee1a1d40f52a35b459a734e6c336a4d69ace51684d734597c3c6379e079c39d40eb9a2cc35c9d29ba35b44e69c97213749a9ccd6935a175485ea548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrl pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrllrrll pass_llllrrrrrrllrrllrrrrrlrlllllrllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d6cd152ad9e8dc473b683cd39b078f0e07951b2b539e1726b5a2c26e2ea4e53c78751b34d49b2d0bca91cf34e43cd3478cd83b1d61d3660d5a966a9acd3583c71c6ad49ab2d46ccd636686d4399a6cc6b346b34d61aad91ad358d6688751cab56b3459b5289d52ad65b25b26a28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78e79b878e700f8763e398f1b00f1f07364d68e6cc6b41bb90e6cc39d61cd98355b334d606e368e71b4356a35a69ad3461f43e0e9ac6cd1cd3583c71cd8738da1ad36366839c6d1ccd86ad46b4d3668c0f37683c73a078f83e346cd586ccd661d63663666c078f839b31ad1cd635a0dd873661ce39b06b4d35a681f1ce1e3983e1f07358d68e69b03e1e1cd358d9b0738da366c3669a81bc38e5a4d68d9a6b1b343aa3956b4d84d5a968d669ac6b361b2d46b34d4c6cb3340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x739e6f8e07375803c73e39d0f1ce00f1e1b9365a3b686e273c38dac41b3b1c8ddc1e6d0dc70372b41bce0f3706e3a83771c879a68e66c0da55b34d4b93560d9c6d26d39a2e4738d58d693599a8707c3e0f34e478e387334d591d8d98d66c0dda68758e66873a3a6b06acb354d669ac0e761d3661ce39a1acd358d66c1b3358d9a3669ac35a6c80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6e79bb073769cd801e6ed078e79680f1f076d0dc637866b648f3639a1e38d5878cd6356601cf8e79683c78e80f8f1d0f61d381f0fa0eb1b346ccd87358d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrlrl pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrll pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b7a1e351bce6c0f3706f0ed3500e6ee0737c6ddc006cba4e94de1b66a1cd39b42734de1e342eb3a51037b81cdf1bc01aba4e94dc769a8734f87342734f1b0bad3441dc370d9ae688f8e6ec06f0d9a770e6366b481bc3669cd8d683e1cc6ec39b07540f5d26a2a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrl pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrl pass_llllrrrrrrllrrllrrrrrlrlllllrllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrllrrl pass_llllrrrrrrllrrllrrrrrlrlllllrllrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrllrl pass_llllrrrrrrllrrllrrrrrlrlllllrllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrlll pass_llllrrrrrrllrrllrrrrrlrlllllrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f0f83f9836ec073c3ce1e69a86d58e59a1d8da366b01e3c3b1b46cd61d36359a0f61d8d86e39b06b3358d68d9a6c079b87360f1e1cd8d9a39a6c0f1e1cd358d9a1b8da366c3669a80dfcc1cdd01e6e873703c7876368d9b0e6c6b4073cdc39b03cd8e6c1f0f0da6c6cd01f383cc6d583d874d83669b1ab31acd86b363583cb1cd346b33586d358d9a1acd358d66c0da6cc6b346cd3586b34d986cd358d668d960dc7346cd86b4d8d9a1b34d6359a36586b36364d58d5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x79bf703f3007376e8737003c7c1fb07dc03678f8e63c6c0f8d8e6c1e3c366c6cc0ec79b1cd079a68f1a6ac0371d8f3639a0f36391e363560f387586d8d6607b0ee1e69a0f98763683c786cd351b36364d86ccd4d3586cd34d98d6680fd836e81cf0f31d61b4d661d3636681e3c3b1b1b361cd8d683d874d86e39a1acd358d66c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrlrll pass_llllrrrrrrllrrllrrrrrlrlllllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x78f1f1cc73603d8770f363903e1f0736358e69ac1b8e68e71b0d69a6cd07336366c363596c9878f0d9a6c8d9b1b346ac3669a9a6acc0f39c3c73078f839b1ad1b4d81f0f0e69b1b34399b1b361b2d41e6c7360f1e1b34d43c71ab1b34d4d06cd358d66c3563669a98d99a3659a6b1acd03cd39a1e3c356a1b336a61e69a8d9c9b0e5a66b06b4d35a686cd3668cd9698d68d599ac6b43596b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cdf1e03c73b8e6c037668734f1cc2734e68bb246f0e66c7363583c7346e39a1aad690e69b3619b2d64c0f8f81cd9a78e39a073669ccd83c6c78d87541e7873703c7876363668ec6cc6b3603c78734d8e69ac1b8e68dc7343596b20769a8ab669ac6ccd8d61d46ab5a689b2d03b1cd5a8733661e73439e1ab50d99b306ab5a687339a3356a4d68e69b3466ad931ad0ea0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrlrrllll pass_llllrrrrrrllrrllrrrrrlrlllllrlrrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1be3e03e3e0737c781d8d9b073cd8f1b03cb91e3c356a00dfc1f7007ee06f980de1d8f3639b03cb91e363560f387961b56359a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrlrrlll pass_llllrrrrrrllrrllrrrrrlrlllllrlrrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3cf06de781e70dd906f8e6c0f361bc365b201bd87361bb439b039b8737606cd6935a3666b531ad01f87de00d9e3cd8f1cc0f34e6c1e3c365b20ec79b1cd81e6c7343c6e1b2d00dc73ad0e6cc3b1d6a1cd981f0f1d83e707636c0e719ab531ad1b39a3356635a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrlrrll pass_llllrrrrrrllrrllrrrrrlrlllllrlrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7e1f036ef839bcc03cde7039bb01e3c3b869b635a47639a3669ac039e6ec1cdc079b878e703c7c1d358d668e69ac00e73cdd839ba03cdd0f1ce078f83b1b31b3361cd8d680f1f1ce1e3981f1cc7360f8786d363668078e79b8739c03c78f8d8e6c03c78798e6c3669b30e9b31acd06ec3b1cd0dd1cd60d666a6b46cd3581ba3a6b0dc734359a6b1acd83666b1ad1b34d86b34d41f0f0e6c6b1b4d8371cd1ccd86b36364399b1b361b3351acd353600
  decide +kernel
