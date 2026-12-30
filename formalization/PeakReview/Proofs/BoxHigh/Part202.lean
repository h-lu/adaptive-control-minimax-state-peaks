module

public import PeakReview.Proofs.BoxHigh.Part201

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7850 leaves, numbered 1564459 through 1572308 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cdd7039e835749d29da730dc78750d99ad20ebc1ce3a878cea3573447c635b34f1b0372e4738f0d6a06d5b345d49a83b1ac6cd1ce39a1d691b4b4d4d99a6a23c73781f18d6cb90d9acc3bc1ce5b21ccd6981cf38f03b1b356a0f1b71cd81b9cd0f1b86ad40e69ce1b1b2d926b47363c6c36a365b498d681b8da39b1ad0d696a8e66c6a6ccd260d56cb4d36a6692ea9350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e4fe0ec6a3d1ceb00f8e639c1cf0f0d9a6a7363503c6e7a1cdd806f1cd83c6f0738b9a40e66e46eb0e6b07951cab999e49a89aad692c7a39c3c73835969a6ccd236b1cb31ad1da36635a1d50da5a99a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrrrlrllrlrlrll pass_llllrrrrrrllrrrlrllrlrlrlr

theorem pass_llllrrrrrrllrrrlrllrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x733669b36839b1e8dc1e5439b1ce1d46ada688de398e6c1cf0de0d9a6a73663581e3c365b2399a733460eab5a4b48d5e8d64e5a17549ca76358d9a39d87343ad235c969a9b33663584d65ac9684
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x78e35733720d9b47b0ec7a07950e6d1ec3a7a07951aaf46d89ae2d08d6ebc0ebc1ce3a837c781f1c35b34de1cc01e8de69ce039bbd0f00f1c751ab9a26ae68b46b669bc3c6a0f1cc7375c06d9749d2839b1cdc1d5c9a86e4e53ac7331acd081cde6780e7a0e6751ae689ae4b46d9a7360e6c7876439c66ad483cd37078f0ecd078cec8d9a73611f18d73368dc73036cd39a1ce3c356c81aada69ccd85d526a03d2ae6c6e1d46ada689ab668b42f2a4e50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6ee3c0f8f073359b372037c707c635bbc0ec6ba83e474eb400e69cd85d627668a73f037cc0d69ec36784e785d483e1b26ae91e63ae6c0eb9b0736370ea07a950f86a6e91d3ae439b307951d2ad9e1c6ad926a20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrlrlrrlllrl pass_llllrrrrrrllrrrlrllrlrlrrlllrr

theorem pass_llllrrrrrrllrrrlrllrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrlrlrrllll pass_llllrrrrrrllrrrlrllrlrlrrlllr

theorem pass_llllrrrrrrllrrrlrllrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e33637cc1ec39e10ea8d573c2ea4ea513573c2eb13ad145c8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrlrlrrlll pass_llllrrrrrrllrrrlrllrlrlrrllr

theorem pass_llllrrrrrrllrrrlrllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e63f83e1b23e61e63ae6c00fe0f86a3d874eb9b007375e039be3c035749d29d7360e71bc1d4371bc1d46ae66c203c6f1bcde0e7ce0078dde87801b9bcf0f01cdde00de873781e6f06f40f1e1e364d963cc7c878d640f19cd368e71b41bc39a3d1b8356b4d03e3c1b8de670763586ef03b1cc06e3c6c6e36839b878e70734d399a6800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrlrlrrll pass_llllrrrrrrllrrrlrllrlrlrrlr

theorem pass_llllrrrrrrllrrrlrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f983f03cd8df01f0f0d5e364d9681f0f0d5e364d9720e66d1bd83b61ce21e541df381f40f1c79c376683b9a1cd39b08f31f1cc7a3a7a01f8731cdc0df0786cd3c6c9ad003c679c3b9a0eb91cd388e7c6c7381e58e6606f8f03e31ad9a6cd03d1cdcd39a039a736176689d929e38d5b48e66c6e361d4365c99a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrrlrllrlrlrrl pass_llllrrrrrrllrrrlrllrlrlrrr

theorem pass_llllrrrrrrllrrrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrrlrllrlrlrl pass_llllrrrrrrllrrrlrllrlrlrr

theorem pass_llllrrrrrrllrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrlrll pass_llllrrrrrrllrrrlrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ee0ee1cfe8781f18d9cf2c3c6b0f473807e3e03e3c1cf0de1e361cf383a6cc003f87c07e1f6039c73cdd839cf8f00373783c6e07c36ee03c7399c87336987c70e786cb64366680ec6f1cf8c1e3c6d01be1cd87a39a0e73a1e39a1b58e66a3568d9a6800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrlrl pass_llllrrrrrrllrrrlrllrlrr

theorem pass_llllrrrrrrllrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrll pass_llllrrrrrrllrrrlrllrlr

theorem pass_llllrrrrrrllrrrlrllrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad363668d58d99a98d599a8d59a6b1b3435a6b343659a9ad3618d9a6c6b346c6ad48d9a6b1acd1b2c6cd35346acd358356ad0d966a6b2d3584
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cb34d66b35169b52c339356ad16359b1b271b26cb46ccd8d686d46ad5a26b34d9a38d90d8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b52ce5395a6b4d61726ad4b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e6e873703c7c1d363668e6c6b03e1e1cd8d68da6c1b8e68e66c359b1b20dce639b06e39b0d9b1b341b639b0d9a6a3669a9ac0e9ac6cd1b34d61acd8d986cd363668d86b34d4d8d5986b36364d58d59a359b03747361ce39a1b34d6359b06cd8d6359b0d9a6a1ad363668d58d969a1ccd8d9a3658d9a6a68d599ac1acd4b4d58d669ac0e66c6cd86cd351b34d4d86acd3586cb34d636686b34d6359b06accd63668d9a6c3569b20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e39d9a0dd876368366d46cd272ccd47334d98d6683cd1e38e1ccd8d591b58d9a359b06ad359a836b1b346ccd86cd636686ad358d66c1acd358d69b0da837474d86e39a1acd8d6359b06cd8d68d9a6c359a6c86cd36359a365a3669a9a0d5ab459cb1b34d4e364d5a0d966a6b34d61c6d26b364b46b363668d63564d99a1b50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ce63c73c0d69b2cd4366a6e4d9618f1b2738b91d68e71399a6c86d46ae5688de1e36b06ec3b1b41ce2e4d963669a9b341b68d936668da6cc6b3436b06d8d98d66c366c6b0d5a6b343566b1acd8703572cd0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1e0dc6ce72378770d9039e1bb0f386ce0e79c1e6399ac078e7703c78dac0d966d2c6e38da4d65a03f0dbc078f0e77079a399c1ceb0da6cc078f0e761d8d987636366c0dd8763686e8e6c1b34d4d9a359a6b00da6b1d8d399c86c6d689cad35a59b2c2e479c3670d9b1ac8ec6cd1b335835a6acd436966a6cb4d618d666a6b46cd361b51ab5a20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r.r pass_llllrrrrrrllrrrlrllrrlllllllrrrrrl pass_llllrrrrrrllrrrlrllrrlllllllrrrrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrrrlrllrrlllllllrrrrl pass_llllrrrrrrllrrrlrllrrlllllllrrrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrlllllllrrrl pass_llllrrrrrrllrrrlrllrrlllllllrrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrlllllllrrl pass_llllrrrrrrllrrrlrllrrlllllllrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllllllrl pass_llllrrrrrrllrrrlrllrrlllllllrr

theorem pass_llllrrrrrrllrrrlrllrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrllllllll pass_llllrrrrrrllrrrlrllrrlllllllr

theorem pass_llllrrrrrrllrrrlrllrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab4da96728b936b458e569ada2cda586726ad5a2c734d38d93568d99a6b436a356ad1359a6cd1c6c86c6b5a26cb353565a6b0ce438dac4
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab4dac59ca2
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b568
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x79c6e0f1c6d68399ad366c1b3639b0e0f8f06cd9a6cd81b366d1b8ec6839b1cde06ad5a03659a9ad3668b936a5835a6cd1726d4b1cd8e6c3636b44d69b36586721c39cc7361ab5686b4d9ca26e4dc58ec6c9b3390d8dad11cdd83c73cf00d6729cce4d6d160e726cb1dc364dc71b486d43ce1b386e36a3673447c6c39c6b0e66b1acc1ad3659a86cb35369a9726ac306ae56872b4d5ab459cb08
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6b636d1369b86723b4e686cf0e1e3c36a356b4436b0d69b2cd44d5ad166cb1b34d9b0e36a4d69b351721c6d48
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrrrlrllrrllllllrrrrl pass_llllrrrrrrllrrrlrllrrllllllrrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllllrrrl pass_llllrrrrrrllrrrlrllrrllllllrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllllrrl pass_llllrrrrrrllrrrlrllrrllllllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrllllllrl pass_llllrrrrrrllrrrlrllrrllllllrr

theorem pass_llllrrrrrrllrrrlrllrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllllll pass_llllrrrrrrllrrrlrllrrllllllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cd8d9a39a6c359b1b30d69b1b346ac3669a9b1ab30d9a6a6ac6acd1acd83565a6b1b34d60d969a6c9acd1acd3586d68359b1ac6b361ab4d46b36364e0d66c6b46b4d86b34d46b36364d586ccd4d3660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x78e760dc78da0e734d1b4d361acd3586cd358d9a0f31ccd587334d986d366359a1ab3358d9a3669b036c6cd1acd86cd8d61b34d6359a1acd358d668d9a6a0
  decide +kernel
