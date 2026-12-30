module

public import PeakReview.Proofs.BoxHigh.Part210

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7742 leaves, numbered 1633889 through 1641630 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78e366ac78cdc8366e46e3b1b21b50de1dc3647b83cc7681ab4d967286cb394d6726b62c383674ced1b88dda1d9c399c07b0f31e0f46eb60395a6e2d369607a3769cc0e6ee3c039c6726b68b1ada8d7344e69cd871b520ed1ae273c38da91e66e0f1c70e66ad686b4e6886ad5a0395a6ae568b36960d5cb345a6d4b1ab4da58f1b2738b90e36a4d5a6d4b3945c870
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x74f3639b03cd8e706e3c35a6ce50379b1bc077b0783c71b4d8e99e364035a6cd85c9b5a2c73639b0da8d5ad1366a6e4d9619b20e71b86d46ad689b34d9b0e3691e3c35a6cd8366c6cdc870d9e3647c3b186b5a1ad35672886b5a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrlllrllrl pass_llllrrrrrrllrrrlrllrrlllrllrr

theorem pass_llllrrrrrrllrrrlrllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrlllrlll pass_llllrrrrrrllrrrlrllrrlllrllr

theorem pass_llllrrrrrrllrrrlrllrrlllrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7c3783b86e6ec1e39d01ce73a1e39c0de1cdc1d8d98d668e6c6b407c783678e6c371cd0366e39a366c1cd8e6c35a6c6cd00e7c781f1e0dc6ec3a6c371cd01cf8de03f0dc1e3c399b1b3601bc39b83c6c9b2e476364d668399d8d91e368d9b06ad5a0e74735874d8d9a1ab35359b06ad358d69b0da0e6e1cd8736358d69b07363668e69b0d66c6c8734d63668d96a3669a9b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b9bb07379e00f1bc1d8dcd8e6c0dcd8e73c07c36e0d9a9b936580f3c1cf1ce1b8f1b01b3c7386e39b039ba1cdc1d364d668d9b1ac00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrlrllllll pass_llllrrrrrrllrrrlrllrrlllrlrlllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6de1cde03c7874ed0ed3986cf0e0f1b673606e6c7360f1e1b5a00f1e1cf38dc0ee36c1e3c35a6cd40f1b9b1cde01b9bb0737603c7c1cd358ec72738d9006ec3b1b9b1cd80ddc1e783678e6371e36c00f1e1b51ab5a26cd366c38da478f0d69b358366c6cda1c3678d91cf0ec6c86ad5a1ad3659a880
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrlrlllll pass_llllrrrrrrllrrrlrllrrlllrlrllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cddc0e6f8f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrlllrlrllll pass_llllrrrrrrllrrrlrllrrlllrlrlllr

theorem pass_llllrrrrrrllrrrlrllrrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bc736f0e6ec01ec3b1b9bb81cdf1e000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrlllrlrlll pass_llllrrrrrrllrrrlrllrrlllrlrllr

theorem pass_llllrrrrrrllrrrlrllrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1d8de39b7cc1b700f876373760e6ee000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrlllrlrll pass_llllrrrrrrllrrrlrllrrlllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8df8f03e31ad9b1cf180f9874f8d8e6ec0037a379bb41cde7003c73be60f801bf1c0e6ec0f8ec63d1bc0737837b0359a6d36581be60f0e726e2c76371399c6d20ec6a78d91d3c3ad873886ad5a079bb81be603c7878d9399723b86b1da36c40f1e1e70d70eb686d3623a75cd079a7383c786d406eb83cf07336837c70798dad39a03696729b3c339356b45800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrlllrlrl pass_llllrrrrrrllrrrlrllrrlllrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrlllrll pass_llllrrrrrrllrrrlrllrrlllrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cddc0e6ec0f1b2738b91b58e693599a83b86c6da35a4798e6c3669b306ae5683cc6d61cd3661d8d98d66c1b2cd4d9a6c1cb335358d669ac36839ce878e70734d63668d9a6b074d98d668e6c6b0d66c6cd0736358da6c359a6a359b1b26ac0da96729ab4d92e4d960
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f1e0e7c3b1b5a0ddc1d8db00d9bb0ec6d60dd874e6073760e6e8372d1ccc6cd351b4d636680f8f81b8dd874d986e39a06e371cd8738d83c73878e61acd358d66c039da1d9cd0e71c1e3b4d0dac6cd072b4d5966a1b8b3696399c6c9ab43878cd8d5936668d99b1ad0dad0d5a6b34476368d9ac3a6c6cd0d669ac6b360d99a6b46b4d86ad43669b1b346cb1b34d4c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrrllllllll pass_llllrrrrrrllrrrlrllrrlllrrlllllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e78373639e340e78f18dd87636c073760e6f380d9ca6b9369603e3c1b3761dc361bcc3b1b3406cde61d8e686ec3a6b039bb078e706d8d64d6668d99ac6cd00d9a7336871b526b4d966a2d1e3371b23b86d86d8d64356ad0e569b4b351399726ac6b34d61c6d620
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7379e039be3c037363c7307c3e0d69b3941f0df03726cb1d8dc4e785c8399ce473c3b61ce21b506f1ced07c3b1b580dec1cdd81ce4dc58ed1cc9b335039bb073741da68e670e669b2369b31acd07636b436b1b30ec6d1b360d966a6b4d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllrrllllllrl pass_llllrrrrrrllrrrlrllrrlllrrllllllrr

theorem pass_llllrrrrrrllrrrlrllrrlllrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrrlllllll pass_llllrrrrrrllrrrlrllrrlllrrllllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f60e6ec0eb687389e3c38dad11e69cd83c786d43c786b366a1b34d9b0c0f31da1da7343678707636d39b0373639cc1e370dad01cad356b459ca0f1b9b1cd81b9b1cd83c7c1ad367281dc378e63c73c0378e7683c78ed39806f839bb039c9b8b1db439c4f1c71b5201ad366c2e4d6ad16366e4733b1b886d46ae5689b2ce539e19c9ad4b0e369078f0da8d5ad13669ccda1c6d48f8737606b4da6cb06cd8f1a6b90e1ccf1b23b1b61b5a39a4356ad0e569b8b394436b40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrrllllll pass_llllrrrrrrllrrrlrllrrlllrrlllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f8f03e3c1b8de7077839cd8e78d01be3c0f8f06cdd876361bce0f38736000e7c7c07e1f03c7873e3e03f0f81cf0de61d8d9a1ce8e6b00e77873701de1cd83c78738d9a39a6b000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrrlllll pass_llllrrrrrrllrrrlrllrrlllrrllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7c7839ec3b1b9bc1e39db400ddc1e78378f1d60dd87636800d9bb0ee1bc73b341e3c740379e07c7839ba3a6c371cd00737c780e6f8f80378e79e03c73ad01f0dec0ee1b89cf0e3691d9c8f1c6c399a6b301be0e6ec0f8d8738d58733635661d63668d99b039e69a1d6399a1d8da369ac1b352e4d58d669ac073e1d8da1ba39b039bb0737076366359b0d9b1ac0e6e1cdc1b3635a3669b074d8d9a39a6b0d66c6cc00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1dc378e79a7380f1cf3639b00378e771cdd803e1d8dcde7039be3c001b760e6ee03ce39b078f0d5ad078f0d9a9b4d60d9b1b3c721b079b8737700f1f06cd63c6c9b2e40f1f0763939c6d23cf06ce1b8d6a369cd106f0ee1b88e76c1f1b43c786d40d69b4b39400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrlllrrlllrll pass_llllrrrrrrllrrrlrllrrlllrrlllrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e3e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllrrlllrl pass_llllrrrrrrllrrrlrllrrlllrrlllrr

theorem pass_llllrrrrrrllrrrlrllrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrlllrrllll pass_llllrrrrrrllrrrlrllrrlllrrlllr

theorem pass_llllrrrrrrllrrrlrllrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x77b07379e00f1f0798db3c6a3e1d8c0dec3a783c73ada01be7039bb03726d2c7635c4e785c80f3c1cf61e3b41bb0ec6da7360073e1d8dcd8e6c06ec3b86f1cc78f1e0039bb81cdf1e01da73439e1c3c786d46ad9a2373639cc1e39b0dad06f839bb035a6d3658366c78d35c87000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrlllrrlll pass_llllrrrrrrllrrrlrllrrlllrrllr

theorem pass_llllrrrrrrllrrrlrllrrlllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6f3e0dec03be60f0733b19e3691d3c3ad873880df1e07c78366eb83cf07336a0df1e07c70dad39a0039e31e8dc1ab95a1ad366cb09b937163b46e27338da43635ab447377037ce035672c78da4d9c5a0f1b2732e4770d4ec6da21b50f3c1ae1d5b4369cd11e63ada0f34e6c1b8f0da81ad36a59ca1b4b394da6e19c9ab5a2c380
  decide +kernel
