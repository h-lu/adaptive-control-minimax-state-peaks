module

public import PeakReview.Proofs.BoxHigh.Part037

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7976 leaves, numbered 294378 through 302353 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bc3c3e3873356cd81ad5cd839b1ce1d41d37370dc0ee31ccd96cd00e9e6c73c079b1e0dc66d35399b406f8c3a6e6c738073639b0ea8d5b351356d345c8e78786cd6366c1b4d8d9b0da86cd8e68d5a8d96a700df1874dc1e3741cb336a4d68d6d1cb4c6cd06b65c8d9b1ce1d43599c8f33878cd586b3598355b334d6035ba39e5839e81e3798370d6cd34734d3561acd8d987635a366c06e33b1ac6cd86e39a0e9d1cd61b8e61acd8d63669b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x74f37c60dc0ee31e33a6da1ce61ba39c037473cf0f00f473ac1cdd06cba4e53ad1ce3c3a86cce41d6c367870d99c7648f8c72d9a73606d723971c0dab64b93507358d68e71cd0dad30d669b334d61878cf26b65c8735986ec3a6c0e79c707635ac1e8dd0734d8d8d96a63668d6c6cc6b3603c6e1cf06b4d39a6c1ce635a39b1b4365ac80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x73771e039ba0d6d39a1b4dc38738dc36b4356b4479c6e0f1e1b5a0f19b34d9b06cd8e6c3603b3c1e38da1ccd69b3435a7361c1e635ad39a0dcd8e707363c36b01cb35356b45a6d4b03e31cb66c73606e6c73839b1e1ab4d9a073ce383cc6b5606cd366c3636a4d69b3471c8e6c6c6ad1acd4e1ab34d41cd8e6c36b0d5ad13669b346c6d23c66ccd46cd34d86b34d60d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bce0f8e1b36d03d874f34dc035c5a7529ce36369369cd871c8399c726b68b476d0d6c4dc786c6d486d6835ae68734e70e1cd370e3b34479c6e0dc786b36683c71b34d9b41b3639cc3ac06d6b45a728752cd35a6cd1c726b5a2c30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x798d7a39da6c0e6f8e00dcddc780e6f301cdd8370ee3c1e38dac1e38d5b360d9a7361c1e70d9b34e6c0d73639b0736370d66b400de7b06e0771c3c674f363703b8c78cd9b1b340de473ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cf60dc3b8f078e3a7b07b0d7846ecf03e38733573401ce37c1f0dc46f30f31ad73600de61d8dae681cddc7806e2e93a535ab9b073639b0ea1cd8dc3a8d5b3440798d6f30e9e6c736039bb8e00de8ddc7039e073743c3cd8dc1b8f0d69b36078ce69b1b360d9b1cd86ad607935b3639a0f34c6ccd5800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x76783c71d9a0f1c76686ae6c23e386cdc73478df006bc731cdc0e6f073c1acf1b26ad00e956cd37878d43a36cb93944dae4d45a0d5b3617549d4a737839bcc0d59ec35e13717520f46e26e2d1e70e66b9a0d6b9a1cd39c381ea543c6c9b2d1d35ae683b1acc1e951aae69b871d6272c21d50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e8de69b80e6f8e0399d1ae689ae68b91e6c737039c6e1ab9c9a8371e1ab99a1b34de1e3643a03cd3706e3c3b4d06e3c3b34356cda11dc783c71b8e723770798d700e66e39c8f61d3d807a3a7a0e6f380e566bb0d6c4d785d48072ada6a73c3c6e21d46d967289b7172728b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x74f37c7037a03cde60dc1b8f0f31ae6c73701ae6c737039b1bc1ab9c9ca073cde60dc0ef43c1e38e9ec1e8d7846ee3c0f31ad5c8003771e07c635be30e9bd1bac1cf00f1bcc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b8f0f8e1ccddc1d8d741e8e9e6c6f001add8763d073771e00e6ecf01cde606ba35b135b1748f38dc1b8f0d5b341e3356cd83669e398750074f37c780e6e80f3743c1b8cf8c72df078d47a37806f1b1ce0e6e1e1ad34e6c6c073cf0f03cc6b71b4736000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1bd0dc3b8f078e3a75b075b83c787506f8f03e387335a7360073375e0778399d41bcc3cc6b9b1cdc00de61d8f34e6c07377a1e01e38ea357344d5cd17235b3639b073639b0d5ad073637a0d5ce4e5836729e34dc87401e635bcc3a79b1cd80e6ee3c00d7a379ec1b80e6f8e01cde7037a0f370de81bc3c3672c7336078f0ec6a78d91bc3ae1ce20dc763711bb0f31ae06b4d967281f1e0e66cf1b23761d8d60399bb83cc6b683d1d3b4d807a375b039bce03999c9b62c768db1367871b2000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6f8f01cf980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6cde70798d79a07a379b1bc00f46f38dc0737c701ccdcd0e69cd86399ce17523cd8e7c073e0dc36678d4d5d206e3c359ccdc8399b46ee0ee1cce07a54039be3c0737981bcd0d6e135b85d48ee3c1e3c359b372078e35a6cdc8366e47b0e9e079501dc783c71ab6683c71ab6686cd3c6c3a0f386cde1e351e375b801af1cc737700e6ee073d81ba4e53af078e3a8733a8d5cd100ea55b368ddc1d8d703ca8d56ce3cd13cc584d56e3b13c585d480
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7a379f306e037e380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7c70e66ce72371d8d40d9bb0f31ae0f46ed807a3760e6f380d9672c78d935c5a03b1b9bc1cdd8079bce073d037a1e1dc39c6399b1b48f31ada1da734366e1c00e69b1b3c6c86d686ad689cb35365c9b4b0d8da46f0ec6b0f46ed039669b2cd960d59cb1ce4dc586c3b46d89b3c38e47670e71c399b5a1ada21ace5686b4d966a380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cde60de83cde0de81bd0f0d9b2c78d4e72078f0ec6a763691bb43b38738e0378770dc46ee0f31ad81ab4d9672c07c78399b8ec6e23761e635c0399bce0f386cdb40f474f34dc01e8dda6c0e6f8e0399c6c9ada2d1d6d0d9b1371e1b1b5200
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6be61d3cd8e6c07377a1e00e6ee3c073e606b669cd839b1cd86d439b1bc1ad366a1ad366c383cd8dc1b8f0d69b36078e369b1b3c720d9b46ce986b5a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e38e9da7341e6c6e0dc786d681bb8f03e38733669b3600dd9e07c70f19ad36681bcc3a6b9b1cd806d370e364d5ad168f1c6b5a1acd9a31b3639b0da36a40df18798d73639bc01e8de7a1e01e3c356cd0d9a6cd870d9a78e61c76688d6cda3c6c1cd8e6e0d66cd0737837a0d9a9e39365a0da6cb1d8d4f1c87501ccd9b1cd839b1cd86d60e6c73d06ab672c1b34da6ac383cd8de0738f0d9a6cd81b8e3c69b46cec6c83678e46f0ec6a1acd5a036a59a6b4d9cb0e3935ad1680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f30e9af46f3c3701cdf18039bbd0f00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrrlr
