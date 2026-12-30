module

public import PeakReview.Proofs.BoxHigh.Part118

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7823 leaves, numbered 922255 through 930077 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73c39c6d1b23c7347346b4d30e69a9aa6ab0d9a6b1a8d6599ac6a4e69a6a6a9aac6ac6b26b28d65535554b566996aa54aa
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3354d9663568d64d658d5a699a35568d54d54d566952
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6accd635a3669b0d669a8d66c6c9b0d9a6a69ac3659a6b1ac395a6a3565a6b1ac9c3569a669aa8d6566a4b659a9aa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab4da96728b4da963566a6b361726acb1b2cd35366871b589ab4d668b90e36a4d5a6cb35168d669ac6b346ac6cd3526accd46ab34d1b1cad3526b2b350c
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b562ce53659a9ac9726a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7358d9a39a68d6698d69b1a9aa3559a8d5669a359a698d959a9ac6a6a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1dc7343c71b2d0f19ab1ab343ac6cd1acd835666b1b346cd360d9a6a69ab31acd1acd3586b4d8d98359b1ac6b346cd351acd35350d9b1ac6b26cb1acd3346ab34359a6a66c9ab46ac8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b37c707c6366ac1bb0e9b303c73b341e39d06cd9a6a39b1c9ab0e5a69ac399a6b1acd03c73a1e39c1b34d66359a359a6b0758d9a3666c39ac6b4359a6b1acc0e78738e68e6687a39b0dc6c359a6b1ac878da364d658d69a66839b1cd1ab1b2cd1ab3361accd635a1b34d6359a1acd8d6359b0d69a86b4d8d9354d96686b4d35354d563560
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrlrrrrrlrl pass_llllrrrrrrllrrllrlrlrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrlrrrrrll pass_llllrrrrrrllrrllrlrlrlrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3353668d9a6c36a3569b344d9a6a66c8d669a9a6acc6b3436b0d5a6acd44d5a6b1acd871b52359b1ac6b361b34d46b34d4e1b2cd350da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b52cd4d5a6b0b9356a58d66c6c9b1ab26ad0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1e0d9b34d4371b2c734d343b1ccd1b33583669a9a6cc6b346b34d60e6c731ab1b2cd1b3361accd8d686cd358d6683599ac6cd1b34d86b34d46b4d8d93560
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7370e6c39a6b1acd0e6c6b1b361b34d4369b1b346ac6cb4d0e6c7346cb1b34d4d1ab33583659a6a6b346b34d60d66c6c9ab1ab31acd86ccd8d61ab4d9a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1dc378e743c74e0378e70f1cd06dc39b839ac6cd1b34d80f8f07371cd1b3607366c6cd839b1cd86b34d40e761d8d98738e6c1accd4d68d9a6c1ccd366359a359a6b0d5ad06b36358d66c3669a8d669b26c1ce368da6c359a6a359b1b26ac3669a9a6b037b07370758d9a3666c39b1ad078ec369ac3a6c6cd0d5a6b1acd81d363668e69ac35a6c6cd0d9a6b1acd1ab07370e6c3669b1b3439a6b1b361b3350d9b1b26ac6acd06b35359a2e4d59635669a9b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrlrrrrrrlrl pass_llllrrrrrrllrrllrlrlrlrrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrlrrrrrrll pass_llllrrrrrrllrrllrlrlrlrrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cad356ad16728
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7c78366ec3a6c371cd80d9ba39b0dc6d07370f1cc3669ac6b3603f0f06e39c6c6cd81b8d9b1b3439b1cd1b2c0ec6d1b35874d8d9a1ab4d6686cb3535a6c386cd36359a3635a6a4734d63668d963669a9a35666b039ba1e39c1b3535a359a6b076366359a39b1ad0d5ab41cd635a39a6c359a6a359b1b26c1e398e6c359b1b2369b1b346ac3669a9a6acc1b52cd4d65a6b039b1cd86b363661cd363668d961b34d4d8d598736393563566359b06accd4d68d9a6c1b34d4d364d668d669ac356a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7c37b03726cb1e371399720e67391d8dc36c6c86d43c768758d9876368d9ac1cad3566a1b2cd58d99a6b43839ba1cdc1b4d98d668d9b1ac1d8da366b0e6c6cd0d59a6b341d363668e69ac359b1b235a6c6cd1ab0395a6ad68b394359b2cd45a6d4b1ab4d635a6c38da935696870
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8dcd8e6c0dce63c7307c37b035a6ce503cf06f1e31bb0ec6e01be1d8ec1bb0ec6c0e6ec1cdd07364d96369b26b34035a6cd85c9b568b1ccdc8f19e36436a3572b44d96729b2d3585c83c6e1b51acd9a26cd3c66d0e36a4737839bb035a6b4d960da6b1d8d35c870ee1a6e3647639a399a1ad5a1cad3566a21b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrl pass_llllrrrrrrllrrllrlrlrlrrrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrlrrrrrrrll pass_llllrrrrrrllrrllrlrlrlrrrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7c3e83ac7331b3351cd6366839d61d3661d38e686cb3535a6c0e71cd8738d86cd3636686b34d6359b0d5a83787361cd358d668736358d9b0d9a6a1b4d8d9a3563659a0d5ab459ca6cb33535a0d969ac6b34d61c6d689ab4d4b91acd364d8d59359a1b50d66c6c9ab1b2cc6ccd1accd8d686ad9a1ab35359b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78f0d5b350d9a6cd84d9b46cec721b51ab95a23c7c1b93963b1b89b8b906cf1b239e1da3990da86ec3cc6e3839d61d8d98395a6b2cd4365a6cb1cccd4d5a1c0d5cad0e569ab4dc59ca2d36a584d6729b3364d69619b49ab566a2c6cd359359a359a6b0dac3569acd1359b1b271b21c6b5688
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrlrrrrrrrrll pass_llllrrrrrrllrrllrlrlrlrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x737781e7837a39c371cd01be3c0f8f07366c6cd00e6f8f01cdf1e01be1e3a1e8e6c0e6ec1cdc1d8d9359a366c6b039b8737073635a35a6c1d363668e69ac359b1b20e6e39a366c1cd8e6c35a6c6cd073639b0d9a6a366c6c9ac039be3c0737c606f1cd1b360e6e1cd8734d8d66839b1cd86b34d46cd8d98d5839b3636473639a3561cd34d356607c78366e368d9b0366cd8d9a1cd8e6c3669a83e386e3669a8738d58e59a0e69ac6cd86cd351acd35361b2cd3586cb34d636680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x76378e783c73ac0378e75a0f878e81f839bb03ad1ce273336476366359a03cf06f61d8da1ba39b01cf47361b8e6839b87361b3635a35a6c036763711ced0ecd1cce06ae56872b4e7169b2c26e33935963669a9b3438d6ad11ceb0e9ac3a71b343566a6b4d83666a6b46cd3586d4359a6b1acd86ad1b34d4c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b77039be3c03cddc0e6f301e3e0f1c9b2e4770dc4dc71b207c3e0f386ce1b3635a4763668d99ac0de70798d9b073ac3a6cc1b4b35365a6b01bc73a1e39c0f86f0758d9a3666b0e6b1b340f86f074d63668e69ac1e38e6c39b1ac35a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrll pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f1cf3639bc01ec3b1bc73b41e39d0037b07379e01e6c7360f1f06ad683c7c1b353726cb06cd8e678d90e0de398f1ced01f0fc0d9ca78d9399681f0dec0ed1b89ccb91d63663666839e1d63991e3b0e9ac1ab566a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrrl pass_llllrrrrrrllrrllrlrlrlrrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrlrrrl pass_llllrrrrrrllrrllrlrlrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrlrlrrl pass_llllrrrrrrllrrllrlrlrlrrr

theorem pass_llllrrrrrrllrrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrlrl pass_llllrrrrrrllrrllrlrlrlrr

theorem pass_llllrrrrrrllrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrlrlrll pass_llllrrrrrrllrrllrlrlrlr
