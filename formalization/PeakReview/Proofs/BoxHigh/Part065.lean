module

public import PeakReview.Proofs.BoxHigh.Part064

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7837 leaves, numbered 503765 through 511601 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cf43c3b8f078ce9da1d9c39c706f30e9b601ade61d36c1cdc0dd1bb073c1ad635663669a8e9ac6cd01d378dc3703b8c7339c6c73600f31add874db41cdd01bc6e86e0e7878758d98d66c39b1cd01bb8c3a6b66c73806ee0f31cb60dd1cec0d9672c7338d936668365a6cb1ad8d9366686d6836b1acc6ccd1d358e686ad359b06b34d66c360e787874d63668e69b074d63668d9b0d669b3606e3639b0d66c6cc359b1b31ab00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6d68b4e53966a6accd3561b1b49ad359a38e438
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6ad56cb3585c9d528
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b36358d9b0d66c6cd0d66c6cd1b2d0d9a6a6ac6b30d9a69ab1ab361b34d60d5a71c9ac6ccd8d9a0d969b1b26b346ccd8d9a1ab59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ccd36364d668d99b1b3435a6b3435a6b3470d9a6c6cd86d46b530d9a6b1b361b363661b363663586ccd4d8d9a0e59a6cb3560
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7a37660e7835b3639a1b36398d69a87333563566c1d8d9b0d69ac0dcd8d8738e3666a1ccd58d59b074d6c3a6b06ccd4d8d936668d9a6c6cd03a6b61d3586e39b06cd358d9a366c6b06cd358d9a3669ac359b1acd80e6738e6c3c6c1b8e6c39b0d9a6b1acd81cd8f0d9b1b34366c6cd1b34d40d69a9c726ccd1b34d636686ad686b3568e1acd8d66c36a36a46cd358d66c359b1b30d9b1b31b0d9a6a6b1acc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cab5a69acd8751b649cb42ea93aa53669a9ab1ab361b3361b34d636686acd9a6b06ad358d9a6c3a86b3359a38d5b243aa36b5a2d3944
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad68b4e94e59a9ad68cd36586d1b526b4d66a38e43a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d2ad5a6d2ce5871b26d5a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b8ce9ac7346e360e71cd1b8d86b34d66c0f1b1ce1acd8d9a1acd8d9a359a8373638738e3669a8733563566c0d5a6b361c6c9ab53391b34d4d58d6636668359a6b361b1b49acd38e46cd35358d66366686b359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x798d73639b035cde0e781cdd0dc366cb1cd4e680de78781e635b8d8e6c0366d1e361ab5a1acd68e1ace58e69ad0da8dac47370dc366b1cd360d9ac73361b50e66c7361ad36686ad3668d80e6c7386b4d9a1ad366a386d356399cd0dad0d6b461b8cd9b1b360d9b1b361ad68366c7386b34d9a1b34d98d81cb34dac59b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ae6c7360e6c6e1b5a0dc6e1ab66c1b34d9b0e0ee3c1e38d9a6cd81ce367346e3a60d9cd1cd86b4d6680eb166a6b4d9b0d8d9359ab46720d6b4669b4b1b34e6c3636935a6cd471c875a0d9b1bc3c6a1d51ae59a26ad5c9ca2e47a3760e6e835672c78e4d99a0d9b2c76364d6686d683ac6ce1acd1ce39b06ab59ac1cb34d66b0e07ac59a1cab5ad169b4b08
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cb396359ad19c9b52c368da935a6cb35871c8d9cb1e34da1b51b589ad3659cb0e3646cec6c8dd87635c0d69b2ce583569ab3961c399c726d8b1da364d9b1b21ab5a1acd68c1ad3966a1ad3659cb0e1ab5a33936a58d966b1acd3586d1b526b4d9a38e435ad0d5ad183572cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb34da9672c38e4ead1635a6cb3961c6c9ab5a3346b8e4db163b86e2738d8d90d6b4356b463659cb1b368ce4da961b46d486ad686b4e59a386d4b39635a6cb35871c9ad68b436a36b10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d3ad83ccdc1b8f0da837c70798e5ad39b00d6d169b4b1b3c3636935a6cd1c720d9c6726d4b1ccda36c4da73871b21ad683c66b4d9a1ad39b0e1b3639c35ac356a61b9b1b0e71c6b4399ac6b341cb34da5a6ac1b2cd63566726ac3683746ecc1cf06b5a734369cc70e666c6b23ac6cd1ad3581b69cc369c70e66c6cc3a6b47360e59a9acd3581d35b0e9ac371cd836669b346cd35836669b346cd361ad36680dad166cb1cb34d966b0d8d935a6cd1c720
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d9e0f1c6d4399ad36686b4e6c383cc6b69cd81ae6c73839b1b86b5a0369672c6b4e68e3936b45a0db166cb1b4e70e364d5ad19c86d60e6c7361ad686ad68c6cd6366c368da91b8cd9a6cd0d9b1b346d0d9a69ab1ab381ad3659cb072cd36a59ac360de71e07c635b34d06e8dd81cd8dc36b435ad13669a9b1b235ab1ab361b34d606e3356b4359ad18d9a69b1b236b1acd86cd3583569b2cd606d6359b0d9a6b0e9ac7360d99a6b1b34d60d99a6cd1b34d61acd680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x79bcc1b8371e1e6366da0d6d39b0734dc360e9e69b81dc783c66b366803719d373639c0f3c3c1b8cd9b1b36037c61d3734d01bb8f03e31ad9b1cd80dd1bb3039c6e1acd686b4d9a386cd8d9b0dac36b11ad9b1cd0d9b1cc6d0e666ac6acd00f8c6b7c61d3734d0737406e6e87839e1c758d9b0d69ac39c73600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6bc6e1cdd80e6f073d06cd639c9b2c0e6ec1b876364e671c8f31ae1b6c35b181d8d4d6c6c8dd875c39c7035a72cd40ef43c1b8f0e9a78d91bc3b86cc078cdd707670e71b41bcc3a6d9a0379c1e635b41e8dd606e334da58d9b46d26cce3900d669b4d961b1b49ad39668e391d8d935c723a7876c3710d69cb3435a72cd470db166cb1ce36364d669c721b586b5a20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1bcc3a6b9bce073d00e6ee3c03c71b8ec6c8dd874dc06f0ec6a39bb0359a6ace581e8dd6c0e6f8e03671c9ad8b476c35c639c6c6d20ec6c9b38ce4770e670e66d1b621acd5a06b9bae0737980e6f306e1e364dc668ec6cc6b68da40e7a1b879c399b0d9ad39a1b4e68e0e9b69cc1e71c3719b501d8d6d83b4dc1b3c360dd9e07c635ab40da59cb1b3638e4d6a5a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x72cd6359c9b4b0da36a4d69cb35871c8ed1b2738e36479c399c35ada1ad8c1ad3966a1ad3659cb0e1ab68cd36a58e6c6e1b46d49ad366c38e435ad0d5ad183572cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b34d9672c38d9356b345c8e671b26b68ce46b5b435b18dc786d1b521acd5a1ad39668e1b52ce58d69b361c726ad68cd0da8dad10
  decide +kernel
