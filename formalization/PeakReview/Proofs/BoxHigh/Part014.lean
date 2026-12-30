module

public import PeakReview.Proofs.BoxHigh.Part013

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7832 leaves, numbered 108127 through 115958 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e39b583761d360d9cb1cb346b33586ccd63668373473361b34d61b4d636686b36358d69b0369ac6b346cd3586cd363661b34d8d9a36668371cd1b361b34d8d91b34d635936586b2cd358359a6b1acd86cd351acd353586cb34d61b2cd358d60d599ac6cd1b34d86b363646b4d8d9a3561b34d4d35986cccd3558d61ab2d358d64359a6a6a9aad1ab46b26b2c6ad34cd4355a6b1ac6a6a9acb346b343566a6a5c9ab1ac8d9669a9acd1acc6c6ad49aacd46b34d1b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cad356a59a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1bcc3b1b3439d1cd60e69b1ab31acd86b36358366ac72cd1acd86ccd8d686b34d6359a0d99ac6b46cd361acd351acd8d93560e6c6cd1b4d1acd31ad34d4d51aacd43669b1b346ac6ccd4c6ab351ab34d0d66c6b1acd86cd351acd364d86cb34d61aad353586ad350d9669ac6b1b26b2c6b2cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ce639b0d69b1b3439a6c6cd1ab0d9a6a6b1ab34366c6c9ab1ab346b360d966a6cd35835a6a5c9ab1acd3586c359a6b1acd86ad46ad364c3666c6b46b4d86b34d46b36364d586cb34d60e569b2cd436b16729b2ccd35870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6d39a33936a58d9b1b39a1b51ab5689ab4d66c3390da35ad1395a6b52cd4672371cd1ccd86ad3646b34d9a386cd3534d646cd35363566359b06b4d6686cb34d5a6b0c6b34d6359b0da8d5a90da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cad36a59ca2e4da96359a6cd19c9ab2c6accd4d9a1b46b5a26ad3668b90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ec3b1b9b1cd80ddc1dc39cd340dc6e39a366c1e39c3c6c35a6c6b341e3639b0d669b2366c6c9ab078f0d9b1b2366c6cd1ab0d9a6a69acc0dcdc39b078dc39a6b1b4d81e370da6c6cd0d9b1b346cb41ce6c73439b1cd86cd350e6c726ac6acd0734d6366c36a356a4d96668d9669ac6cd0373639a1e370d9a6a1e34d58d96687358e59a3599b06ccd4d366359a359a6b06cd3535635668d66c359b1ac359ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7c78371b368d9cd0371b8e68dc7341cdc3c730d66a6b360378dc1e3c371b47336078f0e66c6cd0d9b1b346cd350366c734d6871b526b4d668b91cd358d9b0d5a8d5a6c98d9669a839b1e3986ad5a1ad366a26d358e69b0d8da91b8e68d9b0d669b30d9a6c6cd1b0d9a6a6c6acc1ab95a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e39f1e0371cde37803734e6c1b8e6c386e39b0d5ad0d69b3511b39b1b8e6839b1cdc1ab59a0e6e1cdc1b353669ac1cd358e69ac3680f8f06e356b41b8d9a6cd839b1cd86c1bc6f03c786cd399b03c786ce68e71b41b8e68dc734359acd01b52ce535a6cd619c9b5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrrl pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrl pass_llllrrrrrrllrlrlrrllrrlrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrlrrrrl pass_llllrrrrrrllrlrlrrllrrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrlrrrl pass_llllrrrrrrllrlrlrrllrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrllrrlrrlrrl pass_llllrrrrrrllrlrlrrllrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrllrrlrrlrl pass_llllrrrrrrllrlrlrrllrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrllrrlrrll pass_llllrrrrrrllrlrlrrllrrlrrlr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78cd58d9668d66c3666c6b43669ac6b34359b1ac6b361b34d4359b1b26ac6cb3435a69a9aa6ab1ab0d5969ac6b2359a6a71b26ad1ab4d1b0d669a69a6ab0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab52cd4d669ac38da935a6c968d66c6c9ab1ab26b34368d5ab44
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b52cd4e569ab351726d4b0c
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab69668
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3747361b8e6839b878e61b34d635a6c0e6c7361ad363668734d63668d5839e1ccd8d9a1cd8d9b0d9a6a1cd8d9356356683566a6b3471b26acb1b2cd35366839a9b34734d86b51ab4d9a26cd3533646cd35363566359a1ab5683669b26ac6acc6b361acd8d61acd359a1ab4d6359b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6e69cd83c6e1b50f1bc1ab6686cd366c30e7398de1e341cd8e6e835a6b35073760e6e0da6ac6cd3583c69ad1d3636686d40e569ab568b394356b459ca6cd4e69ac38da9356ad16870e66c734d9a86d46ad5a26cb34d69b0ce474d8d9a39a6b0d5a6c8d669b3470d669a9b1ab21b51acda59a88
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrlrrrrl pass_llllrrrrrrllrlrlrrllrrlrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrlrrrl pass_llllrrrrrrllrlrlrrllrrlrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrllrrlrrrlrrl pass_llllrrrrrrllrlrlrrllrrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrrlrrrlrl pass_llllrrrrrrllrlrlrrllrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrllrrlrrrll pass_llllrrrrrrllrlrlrrllrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b9b87360f86e1cd8d68da683c6c734d351ccd8d4d50e72c734cd1ab3439b1ac6b26b331acd34d51aacd1acd3439c73473346b34d46cd363536586cb34d61aacd346ab3536350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e6ec1cdd03c6f0763734d0dac6cd0ec7346cd80f86f076368d9b0e6c6b41ba3a6b0e71cd0d66c6b1acd039cdc3c6c1cdc39b0e6c6b1b21cd8e636698e69a6a6a83e31ce3561ccd3661b4d98d6686accd635a3669b072cd358d9a3669ac359b1b21acd358d668d998d669a9a1b34d63593658d659a359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7b0ec6e6e873700f61d8e736390371bb83b1cd60dd874d6078e760f1cd839ccd1cd34d1acd3586cd358d9a078e743c7360e69ac6cd1b34d60ec6cc6b361b363586cd363641e3c39c73473343747361b361b34d8d4371b1b26cb1acb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrrlrrrrlrl pass_llllrrrrrrllrlrlrrllrrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrrlrrrrll pass_llllrrrrrrllrlrlrrllrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b34d6359a368d69a935666a35669ac6cd0d5ab43569acd135a6c6b3471b523669ac6b346cb46cd35346acd350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ec3b1b60dd874d60e66ac6b346b361acd8d60dcb1cd346ccd61b3358d9a1acd8d6359b0369ac6cd1b34d86b363646cd36364d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78e7c780dc78db8e40e7370f1b06f0e6c39a6b1b36073639b0d9b1b30e66c6cd1b2c1b366c6cd0e6c7346cb439a69ab1ab340f8f06e371cd1b36073c366c6cd0e6c6cd86cd3506dc7360f1e1b34d43c71ab1b2cd0738d8da6c359a6a359b1b270d99a9a6c8d9a6a69acc6b340f8f073c3669b21e38d96399a9a1b5a399a3669ac1b34d4d8d598d66c359b1ac1cd8d93563659a3666c3599ac6b4359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrllrrlrrrrrllrl pass_llllrrrrrrllrlrlrrllrrlrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrllrrlrrrrrlll pass_llllrrrrrrllrlrlrrllrrlrrrrrllr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x770e72c366b1acc3b1b346b360d59a6b1b346cd360e69a69b31acd1acd3586cd363668359b1ac6b346cd351acd353560
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cdbc39b036e39b078f0e66c6cd03b1b9b1cd81b9b1c8f1b1b2c0e6e1e3986cd358d66c1cd8d68da6c3569a8734d8d9a3658d99a9a1cd8d9a365a3669a9a35669ac0f1e1ce39a39a6b06e39a366c35a6c6cd06e36366c3669a8d669b26ac1e370d9a6a366c6c9ab0d99a9a6cc1acd364e364d968d6669ad03c786cd8d91b363668d586cd3534d661b34d8d598d66c1ab3358d9a3669b06cb34d6359a359a6b0d669b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrllrrlrrrrrlrll pass_llllrrrrrrllrlrlrrllrrlrrrrrlrlr
