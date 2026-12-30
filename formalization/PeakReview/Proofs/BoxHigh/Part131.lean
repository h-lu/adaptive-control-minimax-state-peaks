module

public import PeakReview.Proofs.BoxHigh.Part130

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7933 leaves, numbered 1015424 through 1023356 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x733598d68d99b1ad0d5a8d69a6b34636668d69b1b346ac6cb4c6ccd0d65ad2365a99b1ac6b36358750
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e6c7360f1b86cd364371cd1b2d1b34d4d0dcd351cd34d872cd3583669a9a6cc6b346b34d60d9b1b346ac6cb346b3361ab3358d9a1b34d6359a0d59a6b1b346b34d61acb646b4d8d9a3560d9a6b1acd1acd3586b3636686cd36359a36586b36364d635660d669b345c9a9ab33535a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7336366c365a8d669b26c365a66c3669a9a6cc6b3435a69acd0d599ac6b46cd358750d65ac99b2359a6b1acd86cd351acd35361b2ccd60
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78f0ec7c6c73606e6c7360f1b86cd35079e0dcd3436cb1cd34d03dc1e78373639a06f8e0f31cd581e3c366c6cd0e66c6cd1b2c366c6c9ac6acd0dc731ab1ab346ccd80df1e079c39b2c1bb0ec6cd06e39a356365a98e668d669ac6cd06e69a8e6c726ac39a69a6cc3669acc6b3436669ac6b4d80f1f07636c3669ac3a6b1acd06ec3b1b30dc7360d666b1ad1b34d81ba39ac39c7343669ac6b34359b1ac6b361b34d40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrrllllrrrl pass_llllrrrrrrllrrllrlrrrrrllrrllllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrllllrrl pass_llllrrrrrrllrrllrlrrrrrllrrllllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrllllrl pass_llllrrrrrrllrrllrlrrrrrllrrllllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlllll pass_llllrrrrrrllrrllrlrrrrrllrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6f7079e0dcd8d9b01be3c0f8e1cd96039be3c0737981bc731cd83c6d86d36366836c7361b34d46cd8d93560dcd351cd8e4d58734d34d980e6f8c1e39d81b66c6c8e6c7346cb0e69a6c6acc366b1acc6b3607c78366cd350dc6cb1cd34d0ec73346ccd60d9a6a69b31acd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7379e039be3c03cdd83c7381f0f83b1b346ccd61d358d9a07c37839a6b1cd35839c734738d686b2d641bc731e360de1cd8734d6366c0e6c7361acd8d91cd363668d580ee1bc78e878e6c06f61d361b8e6839b873707358d9a3669b01f1e0e6e39a366c0d9b36366c1cd8e6c3669a81cec3a6cc39c7360d99b1ad1b34d83669ac6b346b34d61acd3668359a6b1acd86ad46b2d930e71ac6cd86cd351acd8d93561b33534d980
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bc78f379839cec01ec3b1bc73878e600dec1cde78079be3c0737980f1e1e78373639a0dcd8d91cd8e68d583e3873561b3635980f1f07c70e6ccd4366ac72cd0ec6cd1b33581be30f31b360e761d35839a69b1ab31acd86b363580f3743c7381f0f83b1b346ccd873635a07c3e0e6b1b34734d839c734733586b4d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrlllrrl pass_llllrrrrrrllrrllrlrrrrrllrrlllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlllrl pass_llllrrrrrrllrrllrlrrrrrllrrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrllll pass_llllrrrrrrllrrllrlrrrrrllrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1f60df380f370e7307c3c39b1ad1b4d81f0f0e69b1b34399b1b361b34d41e6c7343c786cd350f1b46ac6cb340ec7c73878d81f1b1cd83c6e1b363641dc37363983734d4734d3606e39a399b0d66c6c8d69b1b346ac359a6a6c6acc3669a9b1ab31acd80f3c1b9b1cd06e69b239b1cd1ab07c636ac39a6b306cd8d98d58d9663668d599b1ad06e39b0d9a6a3669a9b0d9669ac39669ac6b34359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73bc39b80f8e6c1e3c365b20ec7c73878e606e6c7343c6d86cb640f1b1e361ab51b4d35a68c6ccd1b8d8e71b0d5a8d69a6b346366683c7c1cd8d68e6cc6b41bb0e6c374735835a69ad341b36366c363596b261f0f0e6c6b46d360e71cd1ccd86b34d90e66c6cd86c6b2d4c1ab5334d6356a669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7c3c79a7340f7079c3734d40f1e1b2d91b36399b0d86ad4cd1e3c365a8d9a6a6c35666c0f3639b07c3c39a6c6cd078f0d5a8d9a6cd186e6c730f1b46ac369c9b1ab306b2d9336635a35666b1ad03b1b4c6b46d8e5a636686b2d646d4cd358d669ac360de61d8e686e8e9ac1ad34d6359a359a6b06d58d668d99b0d99b1ad0d9a6c6b341b3358d9a3669ac3596c8d69b1b346c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73f7039be3803cf60e6ec078f0ef06e5b21b35c98798e6ac3666cc039e6ec1cdc079ba1e39c0f87c1d366359a39a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrll pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f0fc0fc3ee01bc39e6736075a39c61dc3cd8e6836b4739a301bc39c6d1e363683e1ce1bb0e6c1b334d8d99a6c076f3073740f1e1f18dac36c6b30ec731acd80f1f076398d68e6b1ad06ec39ac371cd0d669ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrl pass_llllrrrrrrllrrllrlrrrrrllrrllrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrllrlrl pass_llllrrrrrrllrrllrlrrrrrllrrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrllrll pass_llllrrrrrrllrrllrlrrrrrllrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7b83cf06f61e37363c7301ee0f8f06f1b46cd800fc781f1e0e6f8f03e386cd9a6a0de61d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrllrl pass_llllrrrrrrllrrllrlrrrrrllrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlll pass_llllrrrrrrllrrllrlrrrrrllrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73cdd0e6e03cdc39cc1f0f839ac6cd1cd3580ec7c731cd81e6c7360f1e1b34d40dd876361b8e6c1accd635a3669b06d366359a3669ac359b1b341b36358d66c3669a8d66c6c9ac1b8da366c3669a8d66c6c9ab0d9a6a69b303c7c1d8da399b0e6c6b41bb0e9ac371cd0d669ac6b3606e39a399b0d69b1b343669ac6b346cb07c3c369b1b34399b1b361b3350d9b1b26ac6acd06cd358d668d963669a9a35666b0d59a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73bdc0e6ec03cdd839ba078f0f31b586d359876398d66c039e6e1cdc079b878e60f878736358da6c03d8763cd341f30ec6d078f0d9a6a366c6c9ac3669a9a6cc39a69b31acd079b1cd0f1e1b2d43c71ab1ab3436b1acd1accd60d599a9b346cd3581b9639a68d666b0da6b1b34359a6b1acd83666c6b46b4d86b34d41bb0e9b0dc734359a6b1acd8366b1b346cd361acd364359a6b1acd1b2c6cd35340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7c3f03f60fcc06f0f1e6c736079b1c8f1c6ac1dc3cb0dac6b301cf0ee1e69a1b58d9a1d8da366b03dc1e636b06ec3a6c1ccd8d598d66c3666c6b4079ba1cdc0f1e1d8da366c39b1ad03c787363668e69ac1b8e68dc6c35a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrlllrl pass_llllrrrrrrllrrllrlrrrrrllrrlrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllll pass_llllrrrrrrllrrllrlrrrrrllrrlrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c3b18f61d360d66acd436729ad3586369a9b346cd3586d46b359a2371cd1b8d86b4d8d9a1b34d6359b0d86b3636635635660d5cad0da56a6b4d4b93561359a6c9c6c9b2d1b334d6871ab5688d9b1b346ac6cb346accd61ab3358d9a1acd6359a1acd358d69b0da86b4d8d9a3563666a60
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78f0ec79b1cd06e6c723c6c6ac1e70dcb0dac6b303dc1e783734d06f30ec7341e3c3669a8d9b1b26c3666a69b30d9a69b31acd037c70798e6c1bb0e9b306cd363566359b0d99b1ad06e58e69a68d666b0d9a6b1b34359a6b1acd80
  decide +kernel
