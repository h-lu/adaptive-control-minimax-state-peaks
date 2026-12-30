module

public import PeakReview.Proofs.BoxHigh.Part207

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7883 leaves, numbered 1610664 through 1618546 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1be0e6ec0fc3c1bc366c6cd81cf0d9b1b3439b1b346cb41db1cd0f1e1b34d43c71ab1b2cd039dc736079b1cd83c786cd350763736390dcd34734d81cd8e6c356a35a6cd13669a9b1b23669a9b1ab31acd80ec6e6c7341b9a68f1a6ac1d8dac39b1b306cd8d935635668d99b0d666b1b341e38d963669a9a35669ac359a6b1b34359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e3e0f8f07336a1b35a6cd0e69cd8707c78366b4d9b0366cda366c1ce63c730d5ab403766e0771e0e66ad681cf8f03f0dc1cf0d9b1ccd806b68b36a58e6c7361c6d49ad3668b9039f1f01f86f039e1cce68e66c073b8e6c0f3639b078f0d9b1b301cd8e730dad0d69b351369ac734d871b588f1cc7361acd3661b4d8d9a361b34d4d8d5981ce3669b360e6c73986c3c731b8d86b36686cd4d66c30f1e1ccd8d9b06cd8d9b0d69a86cd8d9a356365a9a0e569b52cd40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrrl pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrl pass_llllrrrrrrllrrrlrllrrllllrlrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllllrlrlrllrl pass_llllrrrrrrllrrrlrllrrllllrlrlrllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrlll pass_llllrrrrrrllrrrlrllrrllllrlrlrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ae6c2e4ea539c6e1b51ab5a26cd399b0e36a42eb44ed96728ac53c786b4d9b06cd8d9b90e1b3c6c8de1d8e0d5ab43569ab3511ce3c66d1cce6839d31e39c1ab5683d1ce1b8e686b35359b0734d6359b0da81acda967286d4b394d5a6cd61726ad4b0e1ab935639a6b438dad1355b345c8d69b1b346ac6ccd4c6acd350ea356cb3510bb2cd44
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x737839bb80e569b36960d9b2c78d935721c3b87326ce3691e70db0eae68734dc306e56872b4db459ca237cc1e1e364e71723ad873c278e36a356d10770ced1ad88e9da1da73439e1c0d5cad074ed39a0f3639b06e3c36b0379b1b81dc6f03c71b34d9b00dad16729cd39b0e364d66cd45a0d9e1c6c9acd9a2d1e38dad0d69b344d9b1ce61c6d621b50356d4b39436a59ca72b4d7169b52c2e4d5cad1618
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrlrlrl pass_llllrrrrrrllrrrlrllrrllllrlrlrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrlrll pass_llllrrrrrrllrrrlrllrrllllrlrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1dc373639b039cd8d9a1cd8e68d99a83e386cd9a6a1b35639668366c6cd86b351b34d4e1ab34d46cb4d366359a0f1cd86cd3646cd8d9a3561b34d4d8d661cd34d8d598d66c1b2cd4d69ac0e6c731ab1ab346ccd86b3358d9a1acd358d66c1acd8d635a6c359a83b1b346cd35874d636686b34d6359b06ccd8d68d9a6c359a6c86cd358d668d968d9a6a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7c7c0e786f8f03e3c1b3669b20e7c61e68e66c03c7873e383cd1ccd5839d61b6366078f1b960dd876368371b2d1cd34d86b34d61b34d6359a03b7839ba078f0e7586d3661d3636681e3e0ec6c6cd873635a0dd1cd61b8e686b34d6359b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrllll pass_llllrrrrrrllrrrlrllrrllllrlrlrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78e7e1b7803c78dcdd0e6e00d9bb0ec6e6c7360377079c39cd3501cde780e6f8c0dcd8e6c1e3c369b1b341e370d9a6c8d9b1b346ac1b9b1c8dc7346ac39a69b1ab301cdf1c0f1cec0dcd8e686e39a365a1cd8e4d58d59a1b35639668d666b03e3c1b3669a86cd9639a69b0798d9b0d9a6b06cd3536366359b0d66c6b01b8de61d8d9a1ce8e9ac0f1cec1e39c1b356359a3666c3666c6b40f1e361ba39b06ccd63668d9a6b074d6359a3669ac35a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrlll pass_llllrrrrrrllrrrlrllrrllllrlrlrrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cdd876373639a06ee0f31cd6039bcf01cde606e6c7360f1e1ad3643c6c6cb51b34d4d83734d1b34d872cd3580e6f3078e7606e69a371c9ab0e69a69b30d9b1acc6b3607c70d9b2d0d9ab1acd0ec6cd1b335835669ac6cd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bc73cd8dc078f1e6c73600dec1cdd81d6d0e7863c786d46ad688ee39b078f0da878f0d69b360d9b1b361c039bb07379e01e71cd83c786b4d9a83c786cd6366c1b39a366c36a0dcd8e6c1e3c366c6cd078dc3669a8d9a6c9ac076373639b0373639b07c3c3669b340ee1b9b1cd81ce6c6cc39b1cd1ab03669b361c6d26b3668b46cd8d9a358d66a4d599a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrlll pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x739f1e03c73f0dbc00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrll pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8ddc1e7839e3c79b873603761d8dcd8e6801be3c0f8f06cddc1e70e72c1bcc3b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrl pass_llllrrrrrrllrrrlrllrrllllrlrlrrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrll pass_llllrrrrrrllrrrlrllrrllllrlrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f1c36cd8e6c0f3c63c6e073637835a6cd40ec6e6c73606e6e1cd83e1e1cd358d9b00d69b361726ae568b1b368d9cd0da8d5ab44d669b3471b520e6c7386d46ad689b35399b0e36a46f0f835a6cd60d9b1b361c366c6cd86ad46ad36486b5a0de87c1b4d639a6b07634e68dc6d0dad06e39a399b0d669b2359b1b347078e6c366c6cd0d9b1b346cb0d9a6c9ac6acd06cb353565a6b06b4d668b93658d99a9a6c9acd0e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1da6e0f1e1c3c71ab5a1ad36688ee3c1ccd5ad06cd9a6cd839b1cd86d40d69b52ce50da96729b4e6c2e4d5ad161c366c73c61c6d689ab69b2c2e473639bb035a6ace50d9ca6e4d5870f1b89cb391d8d8e686d61acd6688751ab659a88
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllll pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7c78366f8f03e3c1ad9b1b39a0379c1e7839e398e6c00dc6f383cf073c731b36037c781f1e0d9b3636601ce7c780f1cf8d80db8e68f1cc1cdc36c3566a6d3606d8e6c39a6c6cd0e66b1b361acd41b39b1b360e6c7361b34d439b1cd1ab1b2d4d00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1de878399d8eb683cd39b06e3c368379b1b81dc6e0f1c6b4d9a00e66f3639c0f37837b01e3c369ab1e33720377a1e07c70d738ec6c8dd1cd801f30e9e6c7378039bcf60f00f1e1ad366a1b34d9b0e1b372371d8d436b0d5ab4473366c6cf1b20d9cc78e986d683d874f0737072cd3569ac1b4d9639a9ad0e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllrl pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlll pass_llllrrrrrrllrrrlrllrrllllrlrlrrrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cdd839bcf00f3760e6e078f0ec6c9acd1cd8d9a078f0e9b1b34734d60dc7361b8d86b4d8d9a06e6c7360f1e1cd358d9b03c6e1b3636686cd8d9a35603b1bd1ce1cdc06e6e1ce60f86e1cd8d6366c0770dcd8e6c0e736366c1cd8e6c3669a81bc3a6a371cd0d69acd0d966a6b4d61c3669ac6b361b51acd48d9b1b361b34d46b34d9361b33534d980
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bd874f370e6e8078f1e6e1cd8037cc1cdd81e6c7360dc786ad6837a1e1b394f1b26ad073368d9cd436a0f370e6e078f0d9ab1ccd681e3c399b34734d8371cd1b361ab4d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrlll pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrllr
