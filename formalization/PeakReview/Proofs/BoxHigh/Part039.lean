module

public import PeakReview.Proofs.BoxHigh.Part038

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7500 leaves, numbered 302354 through 309853 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1bdc781f1c399bce3c0ee3c1e38d5b340df18798d78e639bb8001f30e9e6ef43c0737c7000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrll pass_llllrrrrrrllrlrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6d4b2d69b2cd45a6d4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad5a3393696369672c6cd8e3936b161b1b526b4e59a3390da8d6b44e569b52ce5871b2399b586ada2734e6c38d91cf0d9a6cd0e69b3470e69a9ab1ab21ace59a1ab4da59a8e1ab52d356359a6b0da8dac47335635668d99b0d99b1b343566b1acd8359a6b1ad361b50d9a6c6cd1ab46b35381ab4da59a872cd35a9672c386ad36638e4d9635669a9ac36a356b44356ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x72cd356ad169b2c38d9356ad168da966a6b4d668ce4d961c6d26b3568b46cb34d4d9a359a6b0d5ad0d69acd1359a6c9b1b21b51ab95a26d4b353569ac38d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x73356359a3666c3669ac6cd0d669ac6b4d8359a6b46cd361ad3660d9a6c6cd1b3351b34d4d83669b1b346cd351b34d4d61ab34d60d5a969b2c6ccd4d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7370e6ec0ec739a686ce58d66876366c3669ac0e6f186d8d9b07636c369ac1cd35635668d99b0d99b1b340f1b61b4d61d3636686cd358d9a3669b06cd358d9a3669b0d9a6c6cd039ce1b8e6c1b4d63668d9a6c1d358d9a3669ac3669b1b341cd358d668d9a6a3669a9ab039a6a6ac6acd1acd86ccd8d9a1ab4d6359b06b34d6359b0da86b363668d58d969c1b34d8d9a365a3666a6c35669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrrlrllrrlll pass_llllrrrrrrllrlrlrrlrrlrllrrllr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d39a38e4dac58e6c6cd86d46ad49b33538d90da8d5ab44e59a6ad35871b23669a9b1acc6b346b363586ad359b06acd4d66c386b36366358d590
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cdd83c73b03ce1b39a6a1b358d6686d8d9a3666b03b1b6687358d9a1d8d9b0d9a6b0734d35635668d66c3666c6b40ec7361cd35874d636686ccd8d9a3669b06ccd63668d9a6c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7370e6e0ec6e69ce06dc7360f1e1ab5a0763673639b03673639a1b8e68d9a6a039dc7079e0d9ad36681cde3c0de38738d9a6a073370d8da935a6cd19c8dc7361acd986b4d9a31b34d4d8d9039b9e06f1c371cd35078dcd0db1b36078f0d9a6cd0d9b1b346c3669a9ac6acc369a6ac6acd1acd81b8e6c6cd0e6c7346d439a69ab1ab30e66ac6b346ccd836966b1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrlrllrrlrlrl pass_llllrrrrrrllrlrlrrlrrlrllrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrrlrllrrlrll pass_llllrrrrrrllrlrlrrlrrlrllrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ec3b1b69a0dd876366836736366873639a3658734d358d59a1ccd58d668d66c0db8e6878e3669a8734d58d59a1b358d668d99b06ccd4d8d98d668d66c6b039ac6cd1b3361b34d636686b36358d66c1acd8d635a6c359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e39e780dc7378f00dce39b06e3c36b078f0d69b350d9a6cd8706ce6c7360dc7361b34d9b0371cd86cd8d91b3636635603e3c1ccd69cd06ce6c6cd839b1cd86d41bc7839e1b36366c0e786cd8d9a1cd8d9a35681ab5a2d3658d9a6cd871b49ab2d0378f06e39b1b3606e366c6cd0e6c7346ccd06f1b0f1c6cd350e66ac6acd06cd8d9b0da8d5a936599b23666a6c6cc6b36073639b0d69b235a6cc70d99a9b1b239a6a6b1ab346b360d5a6acd40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrlrllrrlrrll pass_llllrrrrrrllrlrlrrlrrlrllrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x770d9cdd839bb803673760f1cec07370e6f03b1b71cd81ce6c7343c6c6cd350770d9cd34366b1acd00f8f0738dc737306e39b601cf0dc736c1bc39b039bb06e39c1b6366c3669ac369ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrlrrl pass_llllrrrrrrllrlrlrrlrrlrllrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrrlrllrrlrl pass_llllrrrrrrllrlrlrrlrrlrllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrrlrllrrll pass_llllrrrrrrllrlrlrrlrrlrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cd39b0e364d5ad19a39c6e1ab5a1acd9a31b36366c3636a4356b4359cb346369672c6b4d9a33936a586c6d48e66cd366c1b3639b0da8736370d69b3435a6cd1c1b39b1cd0e6c7346b4d439a69ab1ab341b2cd4d66a6726ac1b52ce58d69a9c726ad0da1b34d4d8d9359a3666c6cd0d66ad0d69acd1835a72cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad68b3658d9a6cd871b26ad68b436a36b13569b52ce51c7239b1cd86ad686b4d9a31b358d9b0d8da91cd8e6c3669b30d9b1b346c3669a9b1acc1ad3659a872b4d966b0e1acd339356359a6b0da8d5ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6e39b83a6e6c6f01b9c783c786d36366c078de37036e39a1e38d9a6a03771c1d8d9b3639b01cee0f3c1b39a6a06e3c35a6cd0d9a6cd870d9b1cd86b586ad623c786cd8d9a1b363668d5a1b34d4d58d59a039dc1dc36734e41cde30dcc7336073c366c6cd0e6c6cd1acd43669a9ab1ab343c69ab1ab346ccd81b39b1cd0dc7346cd350da726ac6acd0d9ac6b346cd3583669a9b1b26b346b363580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d3cd8e780f3d0dc1b8e3c69b1b39a037718763678d8e6c039b1cdc1ad36686b4d9a8e1b4d963a6a73436a36b4473d0f0d9ab1cd360e69b1b361b58371b47361ab4d9a1acd3668e039c6e1b34d9b06cd366c361b39a371cd0d5ad0d66b3461e3366d1b8d83673478d86ad5a0e6c6e1acd36686cd8d9a3681cb34d5ad169b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x73798370f38dc1b8f0d5ad078e3669b360d9b1cd86d07c70e66cd8e6c0d73639b073637835a6cd403e387335a73606b9b1cd839b1ce1ad681d3cd8dc0f38dc1b8e3669b3601ad3668ce4da9639b1cd86d46d689ad366c38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrrl pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrl pass_llllrrrrrrllrlrlrrlrrlrllrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrlrllrrrlrl pass_llllrrrrrrllrlrlrrlrrlrllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrrlrllrrrll pass_llllrrrrrrllrlrlrrlrrlrllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6d4b3963569b52ce5871c9ad68b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cde60dc3b361b3c3878e36a35b447c70e66b6835b4e6c1cd370e03ce1ccda1ad6d0da731874ed3983ce3706e38da81cb3535b45a6cb03a79a6e0771e0dc71acd681be383ce1b366c73601cd39b0e364d5ad168dc786b5a1ab5a26cd366c363690738dc368da935a6cd1c72399ad36686b4e68e1cd8e6c36a35ad10d5ab40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6f30e9da0e6ecf00dc6726d2c6b68da4d9b1c720d71b26b62d1d6c35c639c6c6d21ab5a0ecd86cf0e1e38dac356d11f1c399ab6835cd39b0734e70d81cb34dac59cb06cb3535b46726d2c360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrlrllrrrrlrl pass_llllrrrrrrllrlrlrrlrrlrllrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrlrllrrrrll pass_llllrrrrrrllrlrlrrlrrlrllrrrrlr
