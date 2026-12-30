module

public import PeakReview.Proofs.BoxHigh.Part058

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7788 leaves, numbered 457156 through 464943 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6f30e9bc6e86e039bb03c674ec3ac6ccc3761d35a06ec3cc733837473a0da59cb1b38e4d581ba37439e0d6c6c9acd1cd8d9a0db1b26b3473639a1ad359a06f1b86e0e7878734d639a6c0e6733639a1b3639a3669a80d6ec3a6d839ba078dd839e8359a6cb1d8d9359a073c38ec6cc6b34738e683a6b1cd1b8e686b34d66c07718f19cd8e68d9b035cd8e61cd8e3669a81b8b39635c6c9acd0da8dac4d5a6b361c6c8e6c6b46cd86b4d9a1acd3668e1b34d4d635640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8e3a6b9b1cde01e6ec1b8371e1e364d5a3a71d8d901bb8f03e31add874d61e37003771e07c70e66cf1b237874e01bcc3a6e6e873807370dc3669b4d58366b1ccd86d0e99e391bc3b1b21acd5a1ad39668e0f1c7339c8de1d3506cf1c8f1ce0d69cb341ba39d0e783659ac734d60d5a6ac734d61b500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrllrrlll pass_llllrrrrrrllrlrlrrrrlllrrrllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7370e7a0d9a9cd36583672c78d361b43b1a9ae391bc3b86e21ad396686b4e59a8e0dc7876353c72378770d906cf1b23761d8d60d69cb3506ee0f31ad83d1bac0dc59b2c6cd8d93599c836669b4b1da364d9c721b5a03659cb1ad39668ce4da960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x798d78d8e6ec037377039e81cf4370ec6c9ccce47635c3b46d880de7a1b81dc783c66ec3b38738e0de61d36b00371d8d47a3781ab4d59cb072cd366cb0d878e4d7168ee1b273363690d5ad0d66ad1873760de0f1c9b8b1dc364d71b20f1b26ccd1d363b46c86ad5a0ec6b61d9b0d9c706ece0f8c6b606cb3535b19c9b2c1b4b39639c71c9acb0da80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrll pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x737c7037a0f363706e3c35a6cd078e366c6cda0d9b1b39a1b581f1c399b3636730366e3a639bc073639bb0359a6ce5803b8e1e38d9a6cd81ccd9b1cd839b1cd86ad681d8d73639b03cdc3781cf0dc3672c734d806b4d9b0e3935ad168d9b1cd86b5a1ab5a31b35369ab0d8da40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrl pass_llllrrrrrrllrlrlrrrrlllrrrllrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrllrrll pass_llllrrrrrrllrlrlrrrrlllrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7cf43703b8f078e39e7c1b81dc783c71d33b1b23761d8d9806f8e0f31af473b41cdd000fc61d8d9e8ddc60e6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrllrrl pass_llllrrrrrrllrlrlrrrrlllrrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrllrl pass_llllrrrrrrllrlrlrrrrlllrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlll pass_llllrrrrrrllrlrlrrrrlllrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x72cd36a59cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ce38e4db1635b61b62734dc36364356b4359ab470d9672c6b35a38e4da961b51b523b3c1b3c361e3359ad0d673470798d6b390dccc72cd81b2ce58d66c6726cb06cb396369c9c726cb0da8736398d8d93666a35a6b1b360d69acd435a6b358703569b4b3960e59a6d62cd961b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cde0dc3672c78d359a0d9ab1d339c86d683a6c763646ec3ce1cce06ad3659cb06b34d9672c360f1c6e3b1b23761e635c06f0ec6c8f473c0d669b2ce581bb0e9db039bce0399c726d8b1b6c36c4d9e1b1b20d71c9ad8cd1d70dc6399b1b486b35680dac59b2c6ad3659cb0e364d5ad19a0d6b4669b2c72cd3566cb0d8da4d69acd1c721b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrllrll pass_llllrrrrrrllrlrlrrrrlllrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6cd366c36369359acd1c723673478d86b359a1ad3668e1ab3963c726ccd0dac36b4435a72cd0d69cb351c36b166cb1ab4d9672c36364d5ad19c86d61ad688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrllrl pass_llllrrrrrrllrlrlrrrrlllrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlll pass_llllrrrrrrllrlrlrrrrlllrrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6d2ce58d69cd1c726b5a2d0da8dac4d5a6cb3961c6c8e6c6e1b5a1ab5a31b34d9b0d8da478cd9a6cd83669cd86c39b1ce1acd46b4d4e06b4d9672c1ab4da59cb0e1ad3668e393658d59b1b26b3435ad0d5ad1835a72cd0d69b2ce5870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6f0ec6c8dd874db0359a6cb3960e59a6ad36586c3671b26b633475b0d9c63c71b46d486b35686b4e59a3839bae0737981ae3935c668eb86e31ccd8da41d8d939c71c8f31cce1ada36c4359acd079c399b435b4e686d39c383a769b079c6e0dc786b5a0369672c6d39a38e4dad160db1672c6cdc38d9356b46686d40d966a6ad68cd36a58369672c6b4e59a38e4dad161b50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrlll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4d668e3936b45a366cb1d8d4e721b586b5a272cd3659cb0d8d90d5ad0d66ad18d9672c6b3568e3936b161b46d48
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b68cd369636786c6d26b4d9a38e435ad0d5ad18e59a6d68b4d961b1b48e66b4e686d39a3873639c36b0d6b4479b1b839c786d683c66cd346cd34d81cb34dac59b2c1cb3535ac669b2c361b34d9a36364d6668d66c6cc6b34359acd0d69acd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b7474f363701cdd039bb8e073c1ada738369b86c371e1ad686ad68c3b8c78cd5ac1ad99a399a6c039e1c7718f19b34d9a0d734d1cd34d60e75874d681d35b363983ccc6ccd83761d360d9a731b46c9accd1acd8d6359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6e38e9d6c1e66e0dc786d06f8e0f31ccd69cd00dd9c1f1c399b606f30e9ada73806cd8ce4da9639c6d46d89b4e6c38d903798798d73639b01e8ddc6078e35a6cd0d69cd1c366c7361b5a1ad68c35cd8e6c1cd8e70d6b41ce3c3669b360d9a6cd86c07335a7360da7361b0e6c6e1ab5a1ab5a30f38dc1b8f0d5ad078cd9b1b360d9b1cd86d40e59a9ab5a334da580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlllrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e33771e0771c3c66cd8d9b01bcc3a6e6c78037c70798d73639b01e8ddc606e38d5ad0d66cd1c366c7361b51b588d6cd8e6c1cd8e70da8738e35a6a35a6a700f46f8c1ce1ad9cd1cd839b1ce1ad366839c66cd351b34d4d60f8c72d586d8d9a06e6c7839c71ad3668396cd346cd34d583a6b5876366835a6cd1c6c9ab3346acd8d98d6680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73760dc3b8f078e36a1ccd69cd8369cd870798d6d39b0373639c1ce370d5ad00f31b36d06b9a7360e69b86c1cf33703b8f078e359b3406d8b3658da7386c6c9acd68ce40e9e6c6e079e1b8371e1b36366c06f8e0f31ad9cd1cd8073639b0d6b4356b46366a73361b46d48dc786cd4d9b06cd8d9b0da1b39a3c6c35a6b3435a6b34701ce370d66b435a6cd1c366c6cda1b51b588e66cd8d9b06cd8e6c36b078d8e70d69b360d69b361b039669b52ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6ee3c0ee3878cddc781f1c399b3639b01bcc3a6e6c6e00379874dcdd0f00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrl pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrlll pass_llllrrrrrrllrlrlrrrrlllrrrlrlrrllr
