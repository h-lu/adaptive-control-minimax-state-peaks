module

public import PeakReview.Proofs.BoxHigh.Part188

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7981 leaves, numbered 1464465 through 1472445 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f8f03e3c1b8dd1cd86e39a039f1e07c6d83c78733636680f86dc1d8e68d99ac3a6b1b341cec3a6b0e71b343666c6b46cd360738d9b0e6c6b0d9a6c6b34359a6b1acd86cd3507370e6c39a6b1acd839b1ac6cd86cd350d9b1b346ac6cb4d0366e3c6c371cd81cdd0e6e0e9ac6b346cd3581cdc3c730d9b1ac6b360e6c6b4734d86b363641cf0dc6d1b360f1cc7361acd8d9839b1b361b34d46cd353606ccd63668d9a6b0d66c6cd0d69b1b346cb0d9a6a6b1ab34359a6c9ab1ab346ccd80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrllllrrrrrllll pass_llllrrrrrrllrrrlrllrllllrrrrrlllr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cf8e0f8d878e3560f1b586d6366839b1cd1b2c6ccd4d86acd3586b34d6366839e1b34d4734d35872cd3661ccd8d98d66c1b3363668d9a6c0e66c6acd1acd86ccd8d686cd36359b06b34d6359b0d96a0ec6d1ccd87358d9a1acd358d66c1acd8d635a6c359a6c86cd363668d968d9a6a6c0d669ac6b4d8751ab6626cb46cd35363566359a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b9b1cd83c6d86cd350d9cd1b1b2d4c3673351cd34d86b34d60d5a99b1ac6ccd8d68366c6c9ab1ab31b3346b3358d9a1acd359a0d9a69b34d86c6b2d930d9a6cc6b346b363586cd3636686cd358d66c3669a86b3636635635660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x739cf8f01e39da036e1cdd81f1e0d9cd8d9a0dc6cd351cd393583cc6cd587336366039bb073760770e71ab0d99b30dac6cd1b336078db4d0dac6cd0ec6d1cd35839699b31ad1acd8d60366f0ec6d0dd1cd81cdd839ce0db1b31acd86cd8d681ce70f1ce0d9b1b346cd360e9ac6cd1cd3586b3636680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllllrrrrrllrlrl pass_llllrrrrrrllrrrlrllrllllrrrrrllrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllllrrrrrllrll pass_llllrrrrrrllrrrlrllrllllrrrrrllrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ccd9e3646f0e9a0f874c73706b4d59a83c6e1cf06ad358e69ac1cd4d5a39b1b0dac0de3639b073c3c369ac6cd81e3c366c6cc366c6cd1ab035ad166cb1acd3668e3693565a0d9a9b4d61c6c9ab568b4734d8d9b0da8d69b24d9699b21b50e6c6c6cd86ad3646b36366386cd35363646cd353635668d66c1ab4d66a1b2cd4d669ac38373639a1e36365a1b39356356686cd6359a3666b06acd353668d669ac1b34d4d8d98d66c359b1ac3569acd06ccd8d9a3669b0d66c6c8d66c6cd1ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce73e381e39d80de1cdd81e7836734d4366ac72d343b1b361b34d6039bb073741e6366b0d9a6cc3a6cc6b36078dac36c6cc3b1b46cd8359a6b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b9bbc381cddc03787c1e6f06f03c71b4d58e67340e5d339a371b41ba39c3c6c3569acd80f31b71b1cd81ce6c734371cd86cd3500f86dc1e636e39a39b039cd8e6c1b639b0d9a6a0f3c1b39b1b21b3666a39a69b01bb8f03e3c1b8d9b1b340e7c7079a3c66ac0e6c6d86b363668734d8d9a35686cd8d93563566873639a35635668d666b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrrrrllrrlrl pass_llllrrrrrrllrrrlrllrllllrrrrrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllllrrrrrllrrll pass_llllrrrrrrllrrrlrllrllllrrrrrllrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e3c3c6db1cd81b9b1cd0f1c6cb41d8dcd3436b1acd03761dc39cd341bcc3b1b36078f0d9a6c8d9b1b31ab0d9a6a6c6cc399b1ab31acd80de70798d9ac1cec3a6cc1e34d58d59a3666c3666b1b341b396399a68d669ac3669ac6cd0d66c6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1bb0ec6e6c73603761de0e7363903c7874d639a399b06e39a3c6c35a6c6cd078da366c3596c8d9b1b346c1e3c366c6cc366c6cd1ab0d9a6a6c6acd0378dc39b06f0f0e69ac6cd81e3c366c6cd0d9b1b346cb506e6c7343c6e1b34d436c7346ac6cb341b34d6366c36a356a4d599a8d969a6cc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e3c3cc7e1d8c7a37407d1ba1cf039e8787635936668e6b1cd01cf3c3c0f8db078f0e66c6cd8037c781f18d6ec3a6c3c6e01bb0ec6e6c73601cdd837a0d59ca7393560dc9b2c76339a1b50ec6b1d351b8e686b4d6686cb3535a6c383c78734da399b06e39a39b0d5a6cd0736366c3669a8d9a6c9b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrlrl pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrll pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6ec3b1b9bcf01ce7c700377079e0d9e39d8371d8da00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrl pass_llllrrrrrrllrrrlrllrllllrrrrrllrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllllrrrrrllrrl pass_llllrrrrrrllrrrlrllrllllrrrrrllrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllllrrrrrllrl pass_llllrrrrrrllrrrlrllrllllrrrrrllrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrrlrllrllllrrrrrlll pass_llllrrrrrrllrrrlrllrllllrrrrrllr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1dc39cdf1e03c73e3e003678e7c7c03c78db70e6e0073760e6ee03e3c1b8de1d8dccd06ec3b1cd01cf0dd876366c1bb0e9ac0f1cec1e3c6c1cd63668d99ac3666b1b3407e1b703c786e8e9ac39c7340f1e1ce3668e6c6b06e39b0dc6c3669ac6b36003e3c1b3c78dbc39b01bb0ec6e6c736006e3761d8dcd8e6c06ee0f386ce69a80e73e3c078e7c606e6e1cd83c78734d6366c0f1b61b363661b363668d960e73639a1b8e68d961cd34d58d59a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrrrrll pass_llllrrrrrrllrrrlrllrllllrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6e6f3c0737c7803e1bc1d8dcdd83c7380e78e70f1cd81b70e6e0e9ac6b34734d603cf06cf1cc6e3606cdc6c6cd839b1cd86b363640378737607c783678e6c371cd0371b8e68d9b073639b0d69b1b340f8f06e366c6cd078f0d9a6a39b1b26ac073e3c0fc36c1e3c399b1b3603c6db1cd81b9b1cd0f1c6cb039b87361cd8d6359b073635a39a6c359b1b21cd363668d99a8d9a6a6c1cd8e68d9a6a3669a9b0d59a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ee0f3c1b3c73b06f0ec6d00df1e07c7c0dc6ec3a6c371cd00f1f07373983b1b30ee1b9a721cd68d6981bb83b8739720df1c1e6366ac0e786ad46cd3668c6ccd1e368d58d9668d599b01bb0e730e761cd983669a7334d8399ad31ad1cce36635a1acb5907c36e83cc6cd61b34d9874d98d66c0e761d8d9873a366c1acd358d9a3669ac0f1b46cd61cd8d9a1acd358d66c1acd8d635a6c3596c80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78f83c6de1cdd806f873703c6f0738da39cc6b40770dce760f1ce80e78e70f1cd81cdd839b83b1b31b3473635a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrrlrllrllllrrrrrrlrll pass_llllrrrrrrllrrrlrllrllllrrrrrrlrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6de1cdd80f1e1cef43780ef0e6ec078f0e79e1f01f1b60f1e1b36366c078db639b0373639a1e3c3669a803c6e6ec1cdd806e6ee0737603e1f0763734d0e72c6cd343b1cd86cd35800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrrrrrlrl pass_llllrrrrrrllrrrlrllrllllrrrrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrrrrrll pass_llllrrrrrrllrrrlrllrllllrrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7379e039cf8f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrrrrrl pass_llllrrrrrrllrrrlrllrllllrrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrrrrl pass_llllrrrrrrllrrrlrllrllllrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrrrl pass_llllrrrrrrllrrrlrllrllllrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrllllrrrl pass_llllrrrrrrllrrrlrllrllllrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllllrrl pass_llllrrrrrrllrrrlrllrllllrrr

theorem pass_llllrrrrrrllrrrlrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllllrl pass_llllrrrrrrllrrrlrllrllllrr

theorem pass_llllrrrrrrllrrrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrlllll pass_llllrrrrrrllrrrlrllrllllr

theorem pass_llllrrrrrrllrrrlrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ae68b9394f1b1cf06da686d3539ac6d09b2d92e42f54a93aa53c71cd34d9b06e368f1cc355ac872e4cd5a9878e6e0e66c736358371cd1cd8d9a1acb5a43669b4d19ab53072ada99a47334d3669ac38d56b24d4e66c6b1b4ce63586ad46b4b5a4c6b4386b4b54cd0baad5a969a2a4
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel
