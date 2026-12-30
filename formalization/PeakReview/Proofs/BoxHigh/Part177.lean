module

public import PeakReview.Proofs.BoxHigh.Part176

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7670 leaves, numbered 1371373 through 1379042 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e38dc9ca7cd0e784e785d9a20de878dc46f34f1cc0f34e6c1e38ed3501ecd150dc78dc47cd39b03cd39b0733a81ecd151b8b34e71d91b34e6d42734e6c2ea908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrllrll pass_llllrrrrrrllrrllrrrrrlllrrrllrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7fae07f1fc000df377e3c073771cd800e6f8e79b1cd80f1e3cd8e68000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlll pass_llllrrrrrrllrrllrrrrrlllrrrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x78f0d5ad0d9a6cd84d9b91b8ed1b8871ab659ca23c786e4dc58f1b89cf0b906cf1b88de1d73439e10da86eb683cd39b078f0e0e79a736079e31f0ee183c7c1ad367280e569ab668b36a50e785c9ab5a2c78f0da8d69b344d9b1ccdb219b521c0da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bcd8e7303e363c73b4078f0d9ca6d939c5a037c73c1f0ec75b401f1e3b4e6c07b0ee1e6d1f0ed86803c7c1db439e13c7871ab5a23cd39b41e3c387c3ee0356b394366c78cdc84035a6cd85c9ab95a2c78cdb23cf07876b4369cd843a8d5b68b3944e6c5c9b5a2c73639b0e356b44d9ca6d939e17217485b520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlrlllll pass_llllrrrrrrllrrllrrrrrlllrrrlrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78f0ed1cf09e3c38dad11e69cd83c7870f1f606ad6a1b34e66e420ddb41da7360f1e1c1bcd39b03cd8f1e3078f0d66ce501cad356b459d4a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlrllll pass_llllrrrrrrllrrllrrrrrlllrrrlrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3c36729b937160e66e46ced1ce21c3787a3711bb4e683cd39cc1e3c3ad01ea546e2cea53c7871b5a26b4d9b0b908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlrlll pass_llllrrrrrrllrrllrrrrrlllrrrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f9eb9a06f9c6e003edf1f70039bb79b80e6f3639b0000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrlrll pass_llllrrrrrrllrrllrrrrrlllrrrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1fcc3a769cd03c78f3639d8c00f8e79b1ee0ef07803e1d8fcf03e3c1d66cd03f1f807ec1f69cd8036d35a3b6869ce35b44001e3c3cd8e78c1e3f036b41fc0fcf00d5b935b4583c66e4770cf1b88707e1dc31f383e3c1b6a03f381fc7806ce94db49b4e6c2e40fe3c07fc1f7001ea369cd139b1cd85b5236b4da6b073639e30e1e3b863dc1e783c0dcad0d9ca6e4d7345841f1e0ed43ad366878e6c383e3f01d9a6cd81e66e47633b4738839b1cdda06ad95a0356d68b39400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7f0f18f7079c3c03f0f18f9874f9a01e3c372729f3439e139e1766880
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrrrlllrrrlrrll pass_llllrrrrrrllrrllrrrrrlllrrrlrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrrlrrl pass_llllrrrrrrllrrllrrrrrlllrrrlrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlrl pass_llllrrrrrrllrrllrrrrrlllrrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlllrrrll pass_llllrrrrrrllrrllrrrrrlllrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x79b91eb9a0eb9a1e3c20df41f9a73601cabc785ab6689ab668a0fd07e69b8072ae785ad9a26d9a287a3784de17523cd39c1e38db93941ccee4e50e69f0f18430
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllrrrl pass_llllrrrrrrllrrllrrrrrlllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrl pass_llllrrrrrrllrrllrrrrrlllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrl pass_llllrrrrrrllrrllrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrllll pass_llllrrrrrrllrrllrrrrrlllr

theorem pass_llllrrrrrrllrrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cd3d1ce6c27370ba90bd4a93d4a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrrrlll pass_llllrrrrrrllrrllrrrrrllr

theorem pass_llllrrrrrrllrrllrrrrrlrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ab5a68ab5a69ad3466ad49a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73cdc39b03cd8f1b07c3c39a69b340f1e6c736079b1cc3c71b2c0dc7346e39a1acb591b36358d66c356a1b2d93361ccd8d9a3563669a9a3566683c7c1d358d9a39a6b06e39a371b0d69b1b341b8da366c3596a359a6c9878f0d9a6a366c6c9ab0d9a6a69b306b2d93356635a359b1ac0f1e1ab1b2d931ad1e34d8d598d686b2d646ad4cd358d669b0d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f8f80f8f073669b340df873701f1b83787334e69a0371cd86b2d64734d639a6b0d86ad93361e398f1cd0d65ac8e69ac6cd8d61ab50d96c99b039b8e68e71cd07370f8738399b1ac6ccd8d607363c6c365ac8e69a734d1873c3b1c7347636399a0f9c1d8d86ec3a7306e4cd8d63666c6b03c6d1b8da1acb591b34d359a68c1acb5a4cd5a93535a5ad266ad4c6b40db51cb931b346f0d5a8e5b2636686b2d646ad4cd358d5a99a6b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllllrl pass_llllrrrrrrllrrllrrrrrlrlllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrllllllll pass_llllrrrrrrllrrllrrrrrlrlllllllr

theorem pass_llllrrrrrrllrrllrrrrrlrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x797239ce18da668db2d91cd8e6c361ad334355ad2365b266c9ac6cb64cd98d613596b25b23786cb64736366c361ad4cd1e3c365b2366c6cd1a356a6686b4b5a46b2d64cd98d6365a99b31ac356a1acb593350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fb81cde700e787783736366c0dad46ce68c3e3c1ce66c733607356a39a7346039e1d8e368ec731ad07b0e6c3761cd9836669b1b334d80f8dd9cd03c78f2e407c3ec0ee39b078f0e69ac734d6078f0d5a8d9a6cd187c6c7360f1e1b363643c786ad46cd35301f0fb03b1b31ad1cd98d6839e5c873661dc3cb4366b306ccd36359a680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrllllllrl pass_llllrrrrrrllrrllrrrrrlrllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlllllll pass_llllrrrrrrllrrllrrrrrlrllllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9a6a36c726ac39a699b30da6b31acd0d669ac6b360d599ac6cd1b34d61acb6435a69acd19b2d4c3669ac6b361b34d46b34d4d86cb3358365a69acd360d69b1b346c6cb31b346accd635a1d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f1ce1e360f878734d6366c0f8786d3636687336366c365a0f3639a1e3c3669a878da3563659a0d9a6c6b346ac6cd3531ab3351ab3358d9a0e71cd1ccd86b34d91ad363668d586cd3534d5986cd364d8d598d66c1b2cd4d69b0366c6cd1ab1b2cd1accd86accd635a1b34d8d6686b34d6359b0d5a83ab1b4d346b33586cd636686cd358d6686ccd8d635a6c3669a86cd363668d58d99a9a0d5ab459ca6cb33535a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d38e68e71ac35a6c6cd0d669ac6b361ab0d66c6cd1ab1ab30da6c6cd1ab1b2cd1ab33583659a9ad3583669a99b26ad1acd35870d99b1ad1ad361d46b34d9235666b1ad1b34d86b34d46b363668d586cd3534d660
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cf0f8e1b6586d58d661d8da366c0fc61e636c1ec3a6c1cd34d3566359a359a6b03d874d86e39a1b33635a35a6c1b4d6359a3669ac359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cec7d1ce1e3981f1cc7360f878734d636681e783cd8d9b03cd8d986e39a35603e1d8f8e639b01ee0f3c1e69b207c3e0e6c6b46d360e71cd1ccd86b3636439c6c6cd86cd351acd8d9360f1b86cd351b36364d586cd3534d980f7079e0f3636681f8e0f31b56078dc366c6c8d9b1b346ac3669a9b1ab30e6c726c6acc6b36079b1cd83c786cd350f1b46cb1b34d4d0ecb51b4d3472cd358365a9a6b1acd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrrl pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrl pass_llllrrrrrrllrrllrrrrrlrlllllrlllrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrlllrl pass_llllrrrrrrllrrllrrrrrlrlllllrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrllll pass_llllrrrrrrllrrllrrrrrlrlllllrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x770d8d6b48f8f06e365b21ccd7260f2a35cd1573639b0e365ac935a1355ad345d48f3639b078f0d96c8738cd96c9879b1cd83c786cb6439b19b2d9306ccd358da99a6b06cd8e71b0d5a8d696b263668e66c6cd1ab1b2d4c7334355ac86b4d35a68cd5a90cf52a55ab52d3536669ac2eb24d44
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x754
  decide +kernel
