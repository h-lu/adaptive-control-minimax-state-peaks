module

public import PeakReview.Proofs.BoxHigh.Part150

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7638 leaves, numbered 1170052 through 1177689 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cf0fc3e06e9c73473360739c6c6cd83c731cd86b34d907c6e0d9b36364371b34d4736393603f8781f87837336366c07e3c0f8e1cd96a078e70f1cc359a6b3439a6b1b4d86d4369b1b346ac6cb530e6c7346ac6cd35346accd603f1e07c7839b34d41bcc3b1b341cd8e6c365a8d9a6a68d9669ac3969a6b1acd06d9b1b3439b1cd86cb0e6c731ab1ab30d9ab1cb346b3360d599a9ad1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrll pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cf34d0f2c733439d1cd60d9669ac6cd1acd3583c71ab1b2cc6b3361b33635a1ad3636683666b1b346cd3586b34d46b4d8d9a3560
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bbc39b80f370e6c1b8e6c6b46d360379b1cd81e6c7343c786cd35037474d61b8e686acd4d66c1b33535a3669b0e1b34d6359a3563669a91ccd8d9b0d96359a6a68d9666b03674d8d9a39a6b07a39c3c734359a9acd078e68e6c359b1b239a6b1acd1ab078f0d9b1b3439b1b346cb0d9b1b26c6acc1ab668b365356669ad039e1cd358d9a1e36366c3669a86cd8d9a356365a9a1e38d58d9a6a68d599ac1ab3353668d9a6b06b36364d8d598d66c3666c6b43569b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrll pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6edf8780e6f8e6803cdf1b6039bcb4078f0f8f06cd9b1b341b3669a8e6c7346ac1db1c8dc6ac399a6b300de6eb0739c079ce878e703c7c1d8d98d668e6c6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrlrrl pass_llllrrrrrrllrrllrrrlrllrrlrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrll pass_llllrrrrrrllrrllrrrlrllrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x72b4e569ab2cd459b528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e3e0eb1ccd1b33587358d68375874d986e39a1acd8d635a6c0dc7361ce3686b4d8d9a1acd358d66c36583e1e1cd3636687336366c3669a86cd8d9a3563659a0d9a6b1acd1b1ad3526accd46accd635a0d9a6b1b346b34d61acd8d91ad363668d586b34d4d35661acd3534d598d6686ad359a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78f0f3639b073c356cd073c3669a8e6c6cd1b079a723c71ab0e669ab3037c6e07c6c366cd3506f34d0f2c73341cd366c2ea4d5963659a6a6cd037c721d9a36686ec3a6b06cd3534d9359a359a6b06e35639a69a3599ac3666b1b34356a6b340f87c1d366359a39a6b073a39ac39c734359a6b1acd0738e68e66c359b1b23669ac6b346ac0e95a6ad3585c9b52c6b3636638d59365a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f379b1cd80f1cf2c03cde69a0f1ce81e3c3cd8e6878e365878cd8d598758d98d99b00e7c73a1e39c07c73878e60f87c1cd8d68da6c039e6c736079b1cd83c786cd35073cd8e43cb473341b34d9b0b9356a58d9a6a69b26b341e3c356b43669b361366c6cd1c6ac8f1c6ac6ccd4d1ab335836ad078f0d963669a9a36599ac3669ac6cd0d5a6b343565a6b1ad361c1d8e8e9ac3a71cd0d669ac6b360d99ac6b46cd361acd350d669ac6b346ac6cd35340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrrlrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrlrll pass_llllrrrrrrllrrllrrrlrllrrlrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78d6d139a73617236b4d9a1cd8e6c27398f1cc36a35a6cd10e356d4ad44d5ad459b529b4d63668e36a4d59685b5236cd8d9b07398e6c36a1cd8e68d58d9a6a61b365a39a69a39669ac1cad3566a1ad3668b93658d599a9ad0c6accd4d9a3669ac36a3569b34438
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab6a568b3a53569acd1726cb1ab33535a19b526ad3668b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e3c3f0f06cd9b1b3606cda6c6cd0e6c7361ab079b1cd0e786cd350e71ab1cb340fe1e07c7839b3636681be383cd1b35607398e6c36a35a6cd13669a99b239a7269ab31acd037c707c6366ac1bb0eb1b3073639a35636598d666c35666b1ad073669a8e6c726b0e69a69b30d9a6b31acd0d5a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b3cf06e1b56b439a73611f1e0dacd9a0db36399b41ce63c730da80f9e07c783ab5a07e3c0fc3e06d9b1ccd806b68b394e6c73616d49ad3668b40fc7c07e1f0373368e71b407f0f03e3c1b99b1b34073639d30e356b51366a9cd3585b523c731cd86ad36686d358d9a31b36364d8d5907669b36839b1cd870e6c78e61ab59a1b3539a6b08dccda366c1e398e6c3569b21e3639b0d9a6a3669b26c0d5b52cd40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrll pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3669b4d60e6c73c61c3e1dc31ee0f3c1b6a06ae95a1b394dd26b9a2c239e1d8d399b48f3706ce1b35ad0e69cd841ec3ce1b8379e07c7839ab5a03569b68b3941f8f03e3c1b5a6cd80df1e07c78366cd3640da7345c9b5a2c73639b0e356a4d9a6a5a0db51b4e689cd8e6c38dad11cd9a6cd0e6c7361c39b1cd1ab1b2d21b50356d4ad0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1be3f00fdc0df3c01b3c66b91dc34db51ae6880ddbce0737c6d801e6f8f8073771cd8039e1f1e0e6d439ad366a1cd8e6c383b8e6c1b8d9a9b341b8d9b1b239b1cd1ab0039b46cf1c871ab95a26b394e5c9ae68b0b91bb43b39a1b88dda736079b1ce60f1e1b5a0356d68b3943659b4a78f0e36b44d69b361721371b51b4e689cd8d9b438da91e3c35a9b360d9b46cd870d9b1b346ac6cd3521b51ab4d5ac59ca20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrrlrl pass_llllrrrrrrllrrllrrrlrllrrlrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrlrrrll pass_llllrrrrrrllrrllrrrlrllrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b34d3566359a359a6b0d66c6c8d9a6b1acd1b0d66c6c9b1ab30d66c6c9b1ab31acd8395a6b3435a6a5c9ab1acd3584
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e3c35ab43669b4d84e66c6cd1c6ad48dc7346ac6cd35346accd436a395a6cb3513565a6b1ad361c6d48d666b1b346cd3586b34d46b4d8d9a386cd3534d590da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cad35659a8b36a535a6c6cd1c6c9ab2d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7f1e03f8e03b36399b07363c730dab41cd8e6c3569b239a6b1b3470766c6cd0e6c7346cb0e6c726c6acc0f3c1e6d1b360771b46cd83c786b34d907c783b363643b34d4736393606b5369b0b935a963669a99ac9ab40f8f0766c6cd07669a8f1b46ac1f18eac3a6b306cd8d934d59359a359b1ac1e370d99a8d9a6c9a3659a6b0e69a69ac6b343569acd03ec1f06d58e598d99b0e66c6b41e63ab0e9b30e9c734359a6b1acd81d38e68e6c6b0d69b1b34359a6b1acd1b2c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrl pass_llllrrrrrrllrrllrrrlrllrrlrrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrllrrlrrrrlll pass_llllrrrrrrllrrllrrrlrllrrlrrrrllr
